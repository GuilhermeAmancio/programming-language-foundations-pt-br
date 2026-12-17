(* Hoare *)

(* Lógica de Hoare, Parte I *)

Set Warnings "-notation-overridden".
From PLF Require Import Maps.
From Stdlib Require Import Bool.
From Stdlib Require Import Arith.
From Stdlib Require Import EqNat.
From Stdlib Require Import PeanoNat. Import Nat.
From Stdlib Require Import Lia.
From PLF Require Export Imp.

(* No capítulo final de Logical Foundations (Software Foundations, volume 1), começamos 
a aplicar as ferramentas matemáticas desenvolvidas na primeira parte do curso ao 
estudo da teoria de uma pequena linguagem de programação, a Imp. 

    - Definimos um tipo de árvores sintáticas abstratas para Imp, juntamente com uma 
      relação de avaliação (uma função parcial sobre estados) que especifica a semântica 
      operacional dos programas. A linguagem que definimos, embora pequena, captura 
      alguns dos principais recursos de linguagens completas como C, C++ e Java, 
      incluindo a noção fundamental de estado mutável e algumas estruturas de controle 
      comuns.

    - Provamos uma série de propriedades metateóricas — ''meta'' no sentido de que são 
      propriedades da linguagem como um todo, e não de programas específicos na 
      linguagem. Estas incluíram:

        - determinismo da avaliação

        - equivalência entre diferentes maneiras de escrever as definições (por 
          exemplo, definições funcionais e relacionais da avaliação de expressões 
          aritméticas)

        - terminação garantida de certas classes de programas

        - corretude (no sentido de preservação de significado) de diversas 
          transformações úteis de programas

        - equivalência comportamental de programas (no capítulo Equiv).

Se parássemos por aqui, já teríamos algo útil: um conjunto de ferramentas para definir
e discutir linguagens de programação e recursos de linguagens que são matematicamente 
precisos, flexíveis e fáceis de trabalhar, aplicados a um conjunto de propriedades 
fundamentais. Todas essas propriedades são aspectos que designers de linguagens, 
desenvolvedores de compiladores e usuários podem se interessar em conhecer. De fato, 
muitas delas são tão fundamentais para a nossa compreensão das linguagens de 
programação com as quais lidamos que talvez não as reconheçamos conscientemente como 
''teoremas''. Mas propriedades que parecem intuitivamente óbvias às vezes podem ser 
bastante sutis (e às vezes também sutilmente erradas!).

Voltaremos ao tema das propriedades metateóricas de linguagens inteiras mais adiante 
neste volume, quando discutirmos tipos e solidez de tipos (type soundness). Neste 
capítulo, porém, nos voltamos para um conjunto diferente de questões. Nosso objetivo 
neste capítulo é desenvolver as ferramentas para trabalhar em alguns exemplos simples 
de verificação de programas — isto é, usar a definição precisa de Imp para provar 
formalmente que programas específicos satisfazem especificações específicas de seu 
comportamento.

Desenvolveremos um sistema de raciocínio chamado Lógica de Floyd-Hoare — frequentemente 
abreviado apenas para Lógica de Hoare — no qual cada uma das construções sintáticas de 
Imp é equipada com uma ''regra de prova'' genérica que pode ser usada para raciocinar 
composicionalmente sobre a corretude de programas que envolvem essa construção.

A Lógica de Hoare originou-se na década de 1960 e continua sendo objeto de intensa 
pesquisa até os dias de hoje. Ela está no cerne de uma infinidade de ferramentas que 
estão sendo usadas na academia e na indústria para especificar e verificar sistemas 
de software reais.

A Lógica de Hoare combina duas belas ideias: uma maneira natural de escrever 
especificações de programas e uma técnica de prova estruturada para provar que os 
programas estão corretos em relação a tais especificações — onde por ''estruturada'' 
queremos dizer que a estrutura das provas espelha diretamente a estrutura dos 
programas aos quais elas se referem. *)

(*************************************** Asserções **********************************)

(* Uma asserção é uma afirmação lógica sobre o estado da memória de um programa — 
formalmente, uma propriedade de estados. *)

Definition Assertion := state -> Prop.

(* Por exemplo, 

    - fun st => st X = 3 vale para os estados st nos quais o valor de X é 3,

    - fun st => True vale para todos os estados, e

    - fun st => False não vale para nenhum estado. *)

(* Exercício *)
(* Parafraseie as seguintes asserções em inglês (ou no seu idioma natural favorito). *)

Module ExAssertions.
Definition assertion1 : Assertion := fun st => st X <= st Y.
Definition assertion2 : Assertion :=
  fun st => st X = 3 \/ st X <= st Y.
Definition assertion3 : Assertion :=
  fun st => st Z * st Z <= st X /\
            ~ (((S (st Z)) * (S (st Z))) <= st X).
Definition assertion4 : Assertion :=
  fun st => st Z = max (st X) (st Y).

(* assertion1: vale para os estados st em que X é menor ou igual a Y 
   assertion2: vale para os estados em que X é igual a 3 ou X é menor ou igual a Y
   assertion3: vale para os estados em que Z multiplicado por Z é menor ou igual a X 
               e o sucessor de Z multiplicado pelo sucessor de Z não é menor ou igual
               a X.
   assertion4: vale para os estados em que Z é igual ao maior entre X e Y. *)
End ExAssertions.

(*** Notações para Asserções ***)

(* Essa forma de escrever asserções pode ser um pouco pesada por dois motivos: (1) 
toda asserção que escrevemos vai começar com fun st =>; e (2) esse estado st é o único 
que usamos para consultar variáveis nas asserções (quase nunca precisaremos falar 
sobre dois estados de memória diferentes ao mesmo tempo). Para discutir exemplos de 
forma informal, adotaremos algumas convenções simplificadoras: vamos omitir o fun st => 
inicial e escrever apenas X para significar st X. Assim, em vez de escrever 

      fun st ⇒ st X = m

escreveremos apenas

      {{ X = m }}.

Aqui, as chaves duplas {{ e }} delimitam o escopo de uma asserção. Veremos mais 
exemplos abaixo.

Esse exemplo também ilustra uma convenção que usaremos ao longo dos capítulos de 
Lógica de Hoare: em asserções informais, letras maiúsculas como X, Y e Z são variáveis 
de Imp, enquanto letras minúsculas como x, y, m e n são variáveis comuns do Rocq 
(do tipo nat). É por isso que, ao traduzir do informal para o formal, substituímos X 
por st X, mas deixamos m como está.

A convenção descrita acima pode ser implementada em Rocq com um pouco de mágica 
sintática, usando coerções (coercions) e escopos de anotação (annotation scopes), de 
forma muito semelhante ao que fizemos com a notação <{ com }> em Imp. Essa nova 
notação eleva (lifts) automaticamente aexps, números e Props para Assertions quando 
aparecem dentro do escopo {{ _ }}, ou quando o Rocq sabe que o tipo de uma expressão é 
Assertion.

Não há necessidade de entender os detalhes de como esses truques de notação funcionam, 
por isso os ocultamos na versão HTML das notas. (Nós mesmos mal entendemos alguns 
deles!) Para os detalhes mais cabulosos, veja o desenvolvimento em Rocq.

Uma pequena limitação dessa abordagem é que não temos uma maneira automática de fazer 
a coerção de uma aplicação de função que aparece dentro de uma asserção para que ela 
faça o uso apropriado do estado quando seus argumentos devem ser interpretados como 
expressões aritméticas de Imp. Em vez disso, introduzimos uma notação #f e1 .. en que 
representa (fun st => f (e1 st) .. (en st)), permitindo-nos marcar manualmente essas 
chamadas de função quando elas forem necessárias como parte de uma asserção.

Ocasionalmente, precisamos ''escapar'' para uma função pura definida em Rocq para 
expressar uma asserção particularmente complicada. Podemos fazer isso usando um 
prefixo $, como em {{ $(raw_rocq) }}.

Por exemplo, {{ $(fun st => forall X, st X = 0) }} indica uma asserção de que toda variável X 
é mapeada para 0 no estado dado.*)

(* Bloco exato do arquivo original do Programming Language Foundations *)
Definition Aexp : Type := state -> nat.

Definition assert_of_Prop (P : Prop) : Assertion := fun _ => P.
Definition Aexp_of_nat (n : nat) : Aexp := fun _ => n.
Definition Aexp_of_aexp (a : aexp) : Aexp := fun st => aeval st a.

Coercion assert_of_Prop : Sortclass >-> Assertion.
Coercion Aexp_of_nat : nat >-> Aexp.
Coercion Aexp_of_aexp : aexp >-> Aexp.

Arguments assert_of_Prop /.
Arguments Aexp_of_nat /.
Arguments Aexp_of_aexp /.

Declare Custom Entry assn.
Declare Scope assertion_scope.
Bind Scope assertion_scope with Assertion.
Bind Scope assertion_scope with Aexp.
Delimit Scope assertion_scope with assertion.

Notation "# f x .. y" := (fun st => (.. (f ((x:Aexp) st)) .. ((y:Aexp) st)))
                  (in custom assn at level 2,
                  f constr at level 0, x custom assn at level 1,
                  y custom assn at level 1) : assertion_scope.

Notation "P -> Q" := (fun st => (P:Assertion) st -> (Q:Assertion) st) (in custom assn at level 99, right associativity) : assertion_scope.
Notation "P <-> Q" := (fun st => (P:Assertion) st <-> (Q:Assertion) st) (in custom assn at level 95) : assertion_scope.

Notation "P \/ Q" := (fun st => (P:Assertion) st \/ (Q:Assertion) st) (in custom assn at level 85, right associativity) : assertion_scope.
Notation "P /\ Q" := (fun st => (P:Assertion) st /\ (Q:Assertion) st) (in custom assn at level 80, right associativity) : assertion_scope.
Notation "~ P" := (fun st => ~ ((P:Assertion) st)) (in custom assn at level 75, right associativity) : assertion_scope.
Notation "a = b" := (fun st => (a:Aexp) st = (b:Aexp) st) (in custom assn at level 70) : assertion_scope.
Notation "a <> b" := (fun st => (a:Aexp) st <> (b:Aexp) st) (in custom assn at level 70) : assertion_scope.
Notation "a <= b" := (fun st => (a:Aexp) st <= (b:Aexp) st) (in custom assn at level 70) : assertion_scope.
Notation "a < b" := (fun st => (a:Aexp) st < (b:Aexp) st) (in custom assn at level 70) : assertion_scope.
Notation "a >= b" := (fun st => (a:Aexp) st >= (b:Aexp) st) (in custom assn at level 70) : assertion_scope.
Notation "a > b" := (fun st => (a:Aexp) st > (b:Aexp) st) (in custom assn at level 70) : assertion_scope.
Notation "'True'" := True.
Notation "'True'" := (fun st => True) (in custom assn at level 0) : assertion_scope.
Notation "'False'" := False.
Notation "'False'" := (fun st => False) (in custom assn at level 0) : assertion_scope.

Notation "a + b" := (fun st => (a:Aexp) st + (b:Aexp) st) (in custom assn at level 50, left associativity) : assertion_scope.
Notation "a - b" := (fun st => (a:Aexp) st - (b:Aexp) st) (in custom assn at level 50, left associativity) : assertion_scope.
Notation "a * b" := (fun st => (a:Aexp) st * (b:Aexp) st) (in custom assn at level 40, left associativity) : assertion_scope.

Notation "( x )" := x (in custom assn at level 0, x at level 99) : assertion_scope.

Notation "$ f" := f (in custom assn at level 0, f constr at level 0) : assertion_scope.
Notation "x" := x (in custom assn at level 0, x constr at level 0) : assertion_scope.

Declare Scope hoare_spec_scope.
Open Scope hoare_spec_scope.

Notation "{{ e }}" := e (at level 2, e custom assn at level 99) : assertion_scope.
Open Scope assertion_scope.

(*** Exemplos de Asserções ***)

(* Aqui estão alguns exemplos de asserções que aproveitam essa nova notação. *)

Module ExamplePrettyAssertions.
Definition assertion1 : Assertion := {{ X = 3 }}.
Definition assertion2 : Assertion := {{ True }}.
Definition assertion3 : Assertion := {{ False }}.
Definition assertion4 : Assertion := {{ True \/ False }}.
Definition assertion5 : Assertion := {{ X <= Y }}.
Definition assertion6 : Assertion := {{ X = 3 \/ X <= Y }}.
Definition assertion7 : Assertion := {{ Z = (#max X Y) }}.
Definition assertion8 : Assertion := {{ Z * Z <= X
                                        /\ ~ (((#S Z) * (#S Z)) <= X) }}.
Definition assertion9 : Assertion := {{ #add X Y > #max Y X }}.
End ExamplePrettyAssertions.

(*** Implicação de Asserções ***)

(* Dadas duas asserções P e Q, dizemos que P implica Q, escrito P ->> Q, se, 
sempre que P vale em algum estado st, Q também vale. *)

Definition assert_implies (P Q : Assertion) : Prop :=
  forall st, P st -> Q st.

(* Note que a notação para implicação de asserções é análoga à implicação 
''usual'' do Rocq, ->. *)

Notation "P ->> Q" := (assert_implies P Q)
                        (at level 80) : hoare_spec_scope.

(* Também precisaremos da variante ''se e somente se'' (iff) da implicação entre 
asserções: *)

Notation "P <<->> Q" := (P ->> Q /\ Q ->> P)
                          (at level 80) : hoare_spec_scope.

(* (A anotação hoare_spec_scope aqui informa ao Rocq que essa notação não é 
global, mas destinada a ser usada em contextos específicos.) *)

(************************** Triplas de Hoare, Informalmente *************************)

(* Uma tripla de Hoare é uma afirmação sobre o estado antes e depois da execução 
de um comando. A notação padrão é

      {P} c {Q}

significando:

    - Se o comando c inicia a execução em um estado que satisfaz a asserção P,

    - e se c eventualmente termina em algum estado final,

    - então esse estado final satisfará a asserção Q.

A asserção P é chamada de pré-condição da tripla, e Q é a pós-condição.

Como chaves simples já são usadas para outras coisas no Rocq, escreveremos 
triplas de Hoare com chaves duplas:

      {{P}} c {{Q}}

Por exemplo,

    - A tripla de Hoare

          {{X = 0}} X := X + 1 {{X = 1}}

      afirma que o comando X := X + 1 transformará um estado no qual X = 0 
      em um estado no qual X = 1.

    - Por outro lado,

          forall m, {{X = m}} X := X + 1 {{X = m + 1}}

      é uma proposição afirmando que a tripla de Hoare {{X = m}} X := X + 1 
      {{X = m + 1}} é válida para qualquer escolha de m. Note que m nas duas 
      asserções é uma referência à variável m do Rocq, que está ligada fora da 
      tripla de Hoare. *)

(* Exercício *)
(* Parafraseie o texto a seguir em português. *)

(*    1) {{True}} c {{X = 5}}
          Se c terminar, a partir de qualquer estado inicial, o estado final 
          tem X = 5.

      2) ∀ m, {{X = m}} c {{X = m + 5)}}
         Para todo m, se c termina a partir de um estado em que X = m, o estado
         final tem X = m + 5. Ou seja, c soma 5 a X.

      3) {{X ≤ Y}} c {{Y ≤ X}}
         Se c termina a partir de um estado em que X ≤ Y, o estado final tem 
         Y ≤ X.

      4) {{True}} c {{False}}
         c não termina a partir de nenhum estado inicial (diverge sempre), pois 
         nenhum estado final satisfaz False.

      5) ∀ m, {{X = m}} c {{Y = real_fact m}}
         Para todo m, se c termina a partir de um estado em que X = m, o estado 
         final tem Y igual ao fatorial de m. Ou seja, c calcula em Y o fatorial 
         de X.

      6) ∀ m, {{X = m}} c {{(Z × Z) ≤ m ∧ ¬ (((S Z) × (S Z)) ≤ m)}}
         Para todo m, se c termina a partir de um estado em que X = m, o estado
         final tem Z × Z ≤ m, mas (Z + 1) × (Z + 1) > m. Ou seja, Z é a raiz 
         quadrada inteira (arredondada para baixo) de m. *)

(* Exercício *)
(* Quais das seguintes triplas de Hoare são válidas — ou seja, a relação afirmada 
   entre P, c e Q é verdadeira?

    1) {{True}} X := 5 {{X = 5}}
        Resposta: Válida. Independentemente do estado inicial (True), após atribuir 5 a X, 
        a pós-condição X = 5 é satisfeita.

    2) {{X = 2}} X := X + 1 {{X = 3}}
        Resposta: Válida. Partindo de um estado em que X = 2, ao incrementar X em 1, o 
        estado final satisfaz X = 3.

    3) {{True}} X := 5; Y := 0 {{X = 5}}
        Resposta: Válida. Após atribuir 5 a X e 0 a Y, o valor de X permanece 5, 
        satisfazendo X = 5.

    4) {{X = 2 ∧ X = 3}} X := 5 {{X = 0}}
        Resposta: Válida. A pré-condição X = 2 ∧ X = 3 é impossível de ser satisfeita 
        em qualquer estado; logo, a implicação é verdadeira por vacuidade.

    5) {{True}} skip {{False}}
        Resposta: Inválida. Partindo de qualquer estado (True), o comando skip termina 
        sem alterar o estado, nunca podendo alcançar um estado que satisfaça False.

    6) {{False}} skip {{True}}
        Resposta: Válida. Como nenhum estado inicial satisfaz False, a tripla é verdadeira 
        por vacuidade.

    7) {{True}} while true do skip end {{False}}
        Resposta: Válida. O laço while true do skip end nunca termina. Como a correção 
        parcial exige a pós-condição apenas em caso de término, a tripla é válida por 
        vacuidade.

    8) {{X = 0}}
         while X = 0 do X := X + 1 end
      {{X = 1}}
        Resposta: Válida. Com X = 0 inicialmente, o laço executa uma única vez, 
        atualizando X para 1 e encerrando em seguida, satisfazendo X = 1.

    9) {{X = 1}}
         while X ≠ 0 do X := X + 1 end
      {{X = 100}}
        Resposta: Válida. Iniciando com X = 1 e incrementando X a cada iteração, a 
        condição X ≠ 0 permanece sempre verdadeira (nos naturais/inteiros) e o laço 
        nunca termina, tornando a tripla válida na correção parcial. *)

(*************************** Triplas de Hoare, Formalmente ***************************)

(* Formalizamos triplas de Hoare válidas no Rocq da seguinte forma: *)

Definition valid_hoare_triple
           (P : Assertion) (c : com) (Q : Assertion) : Prop :=
  forall st st',
     st =[ c ]=> st' ->
     P st ->
     Q st'.
    
(* Notação para triplas de Hoare *)

Notation "{{ P }} c {{ Q }}" :=
  (valid_hoare_triple P c Q)
    (at level 2, P custom assn at level 99, c custom com at level 99,
     Q custom assn at level 99)
    : hoare_spec_scope.

(* Exercício *)
(* Prove que, se Q vale em todo estado, então qualquer tripla que tenha Q como 
pós-condição é válida. *)

Theorem hoare_post_true : forall (P Q : Assertion) c,
  (forall st, Q st) ->
  {{P}} c {{Q}}.
Proof.
  intros P Q c HQ.
  unfold valid_hoare_triple.
  intros st st'.
  intros Hc HP.
  apply HQ.
Qed.

(* Prove que, se P não vale em nenhum estado, então qualquer tripla que tenha P como 
pré-condição é válida. *)

Theorem hoare_pre_false : forall (P Q : Assertion) c,
  (forall st, ~ (P st)) ->
  {{P}} c {{Q}}.
Proof.
  intros P Q c HnP.
  unfold valid_hoare_triple.
  intros st st' Hc HP.
  apply HnP in HP.
  inversion HP.
Qed. 

(********************************** Regras de Prova *********************************)

(* O objetivo da lógica de Hoare é fornecer um método composicional para provar a 
validade de triplas de Hoare específicas. Isto é, queremos que a estrutura da prova de 
correção de um programa espelhe a estrutura do próprio programa. Para esse fim, nas 
seções abaixo, apresentaremos uma regra para raciocinar sobre cada uma das diferentes 
formas sintáticas de comandos em Imp — uma para atribuição, uma para sequenciamento, 
uma para condicionais, etc. — além de algumas regras ''estruturais'' para conectar as
partes. Seremos então capazes de provar que programas estão corretos usando essas 
regras de prova, sem nunca precisar desdobrar (unfold) a definição de 
valid_hoare_triple. *)

(*** Skip ***)

(* Como skip não altera o estado, ele preserva qualquer asserção P: 

  	              --------------------- (hoare_skip)  
                  {{ P }} skip {{ P }}	
,*)

Theorem hoare_skip : forall P,
     {{P}} skip {{P}}.
Proof.
  intros P st st' H HP. inversion H; subst. assumption.
Qed.

(*** Sequenciamento ***)

(* Se o comando c1 leva qualquer estado em que P vale a um estado em que Q vale, e se 
c2 leva qualquer estado em que Q vale a um estado em que R vale, então executar c1 
seguido de c2 levará qualquer estado em que P vale a um estado em que R vale: 

                    {{ P }} c1 {{ Q }}	
                    {{ Q }} c2 {{ R }}	
                  ---------------------- (hoare_seq)  
                  {{ P }} c1;c2 {{ R }}	 *)

Theorem hoare_seq : forall P Q R c1 c2,
     {{Q}} c2 {{R}} ->
     {{P}} c1 {{Q}} ->
     {{P}} c1; c2 {{R}}.
Proof.
  intros P Q R c1 c2 H1 H2 st st' H12 Pre.
  inversion H12; subst.
  eauto. 
Qed.

(* Observe que, na regra formal hoare_seq, as premissas são dadas em ordem inversa 
(c2 antes de c1). Isso corresponde ao fluxo natural de informação em muitas das 
situações em que usaremos a regra, já que a maneira natural de construir uma prova em 
lógica de Hoare é começar pelo final do programa (com a pós-condição final) e empurrar 
as pós-condições para trás através dos comandos até chegarmos ao início. *)

(*** Atribuição ***)

(* A regra de atribuição é a mais fundamental das regras de prova da lógica de Hoare. 
Veja como ela funciona.

Considere esta tripla de Hoare incompleta: 

       {{ ??? }}  X := Y  {{ X = 1 }}

Queremos atribuir Y a X e terminar em um estado em que X seja 1. Qual poderia ser a 
pré-condição?

Uma possibilidade é Y = 1, porque, se Y já é 1, atribuí-lo a X faz com que X seja 1. 
Isso leva a uma tripla de Hoare válida:

       {{ Y = 1 }}  X := Y  {{ X = 1 }}

Pode parecer que descobrir essa pré-condição exigiu alguma reflexão esperta. Mas há 
uma maneira mecânica de fazer isso: se pegarmos a pós-condição X = 1 e nela 
substituirmos X por Y — isto é, substituirmos o lado esquerdo do comando de atribuição 
pelo lado direito —, obtemos a pré-condição Y = 1.

Essa mesma ideia funciona em casos mais complicados. Por exemplo:

       {{ ??? }}  X := X + Y  {{ X = 1 }}

Se substituirmos o X em X = 1 por X + Y, obtemos X + Y = 1. Isso novamente leva a uma 
tripla de Hoare válida:

       {{ X + Y = 1 }}  X := X + Y  {{ X = 1 }}

Por que essa técnica funciona? A pós-condição identifica alguma propriedade P que 
queremos que valha para a variável X que está sendo atribuída. Nesse caso, P é ''é 
igual a 1''. Para completar a tripla e torná-la válida, precisamos identificar uma 
pré-condição que garanta que essa propriedade valerá para X. Tal pré-condição deve 
assegurar que a mesma propriedade valha para aquilo que está sendo atribuído a X. 
Assim, no exemplo, precisamos que ''é igual a 1'' valha para X + Y. É exatamente isso 
que a técnica garante.

Em geral, a pós-condição pode ser alguma asserção arbitrária Q, e o lado direito da 
atribuição pode ser alguma expressão aritmética arbitrária a: 

       {{ ??? }}  X := a  {{ Q }}
       
A pré-condição seria então Q, mas com quaisquer ocorrências de X nela substituídas por 
a. Vamos introduzir uma notação para essa ideia de substituir ocorrências: definimos 
Q [X ⊢> a] como significando ''Q com a substituído no lugar de X''.

Isso produz a regra da lógica de Hoare para atribuição:

      {{ Q [X ⊢> a] }}  X := a  {{ Q }}

Uma forma de ler essa regra é: se você quer que o comando X := a termine em um estado 
que satisfaz a asserção Q, então basta começar em um estado que também satisfaz Q, 
exceto onde a é substituído por cada ocorrência de X.

Para muitas pessoas, essa regra parece ''de trás para frente'' no início, porque 
avança da pós-condição para a pré-condição. Na verdade, faz bastante sentido ir nessa 
direção: a pós-condição costuma ser o que é mais importante, porque ela caracteriza o 
que será verdade após executar o código.

Ainda assim, também é possível formular uma regra de atribuição ''para frente''. 
Faremos isso mais tarde em alguns exercícios.

Aqui estão algumas instâncias válidas da regra de atribuição:      
    
      {{ (X ≤ 5) [X ⊢> X + 1] }}         (isto é, X + 1 ≤ 5)
        X := X + 1
      {{ X ≤ 5 }}

      {{ (X = 3) [X ⊢> 3] }}              (isto é, 3 = 3)
        X := 3
      {{ X = 3 }}

      {{ (0 ≤ X ∧ X ≤ 5) [X ⊢> 3] }}  (isto é, 0 ≤ 3 ∧ 3 ≤ 5)
        X := 3
      {{ 0 ≤ X ∧ X ≤ 5 }}  
      
Para formalizar a regra, devemos primeiro formalizar a ideia de ''substituir uma 
expressão por uma variável de Imp em uma asserção'', a que chamamos de substituição de 
asserção, ou assertion_sub.

Intuitivamente, dada uma proposição P, uma variável X e uma expressão aritmética a, 
queremos derivar outra proposição P' que seja exatamente igual a P, exceto que P' deve 
mencionar a onde quer que P mencione X.

Essa operação está relacionada à ideia de substituir expressões de Imp por variáveis 
de Imp que vimos em Equiv (subst_aexp e afins). A diferença é que, aqui, P é uma 
asserção arbitrária do Rocq, então não podemos ''editar'' diretamente o seu texto.

No entanto, podemos alcançar o mesmo efeito avaliando P em um estado atualizado, 
definido da seguinte forma: *)

Definition assertion_sub X (a:aexp) (P:Assertion) : Assertion :=
  fun (st : state) => P (X !-> (aeval st a); st).

Notation "P [ X ⊢> a ]" := (assertion_sub X a P)
                              (in custom assn at level 10, left associativity,
                               P custom assn, X global, a custom com)
                          : assertion_scope.

(* Essa notação nos permite escrever essa operação como: 

        P[ X ⊢> a ]
        
Isto é, P [X ⊢> a] representa uma asserção — vamos chamá-la de P' — que se comporta 
exatamente como P, exceto que, onde quer que P consulte a variável X no estado atual, 
P' usa, em vez disso, o valor da expressão a.

Para ver como isso funciona em mais detalhes, vamos calcular o que acontece com alguns 
exemplos. Primeiro, suponha que P' seja (X ≤ 5) [X ⊢> 3] — isto é, mais formalmente, 
P' é a expressão Rocq

    fun st ⇒
      (fun st' ⇒ st' X ≤ 5)
      (X !-> aeval st 3 ; st),
      
que simplifica para

    fun st ⇒
      (fun st' ⇒ st' X ≤ 5)
      (X !-> 3 ; st)
      
e simplifica ainda mais para

    fun st ⇒
      ((X !-> 3 ; st) X) ≤ 5
      
e, finalmente, para 

    fun st ⇒
      3 ≤ 5.
      
Isto é, P' é a asserção de que 3 é menor ou igual a 5 (como esperado). 

Para um exemplo mais interessante, suponha que P' seja (X ≤ 5) [X ⊢> X + 1]. 
Formalmente, P' é a expressão Rocq:

    fun st ⇒
      (fun st' ⇒ st' X ≤ 5)
      (X !-> aeval st (X + 1); st),

que simplifica para      
      
    fun st ⇒
      (X !-> aeval st (X + 1) ; st) X ≤ 5

e simplifica ainda mais para

    fun st ⇒
      (aeval st (X + 1)) ≤ 5.

Isto é, P' é a asserção de que X + 1 é no máximo 5.

Podemos demonstrar formalmente que capturamos o significado intuitivo de substituição 
de asserção'' provando algumas equivalências lógicas de exemplo: *)

Example equivalent_assertion1 :
  {{ (X <= 5) [X ⊢> 3] }} <<->> {{ 3 <= 5 }}.
Proof.
  split; unfold assert_implies, assertion_sub; intros st H;
  simpl in *; apply H.
Qed.

Example equivalent_assertion2 :
  {{ (X <= 5) [X ⊢> X + 1] }} <<->> {{ (X + 1) <= 5 }}.
Proof.
  split; unfold assert_implies, assertion_sub; intros st H;
  simpl in *; apply H.
Qed.

(* Agora, usando a operação de substituição que acabamos de definir, podemos 
apresentar a regra de prova precisa para a atribuição:

      	   --------------------------- (hoare_asgn)  
           {{Q [X ⊢> a]}} X := a {{Q}}	
 
Podemos provar formalmente que essa regra é de fato válida. *)

Theorem hoare_asgn : forall Q X (a:aexp),
  {{Q [X ⊢> a]}} X := a {{Q}}.
Proof.
  intros Q X a st st' HE HQ.
  inversion HE. subst.
  unfold assertion_sub in HQ. simpl in HQ. assumption. Qed.

(* Aqui está uma primeira prova formal de uma tripla de Hoare usando esta regra. *)

Example assertion_sub_example :
  {{(X < 5) [X ⊢> X + 1]}}
    X := X + 1
  {{X < 5}}.
Proof.
  apply hoare_asgn. Qed.

(* É claro que provavelmente preferiríamos trabalhar com esta tripla mais simples: 

      {{X < 4}} X := X + 1 {{X < 5}}
      
Veremos como fazer isso na próxima seção.

Complete estas triplas de Hoare fornecendo uma pré-condição apropriada usando ∃ e, em 
seguida, prove-as com apply hoare_asgn. Se você perceber que essa tática não é 
suficiente, verifique novamente se você completou a tripla corretamente. *)

(* Exemplo *)

Example hoare_asgn_examples1 :
  exists P,
    {{ P }}
      X := 2 * X
    {{ X <= 10 }}.
Proof.
  exists {{(X <= 10) [X ⊢> 2 * X]}}.
  apply hoare_asgn.
Qed.

Example hoare_asgn_examples2 :
  exists P,
    {{ P }}
      X := 3
    {{ 0 <= X /\ X <= 5 }}.
Proof.
  exists {{(0 <= X /\ X <= 5) [X ⊢> 3]}}.
  apply hoare_asgn.
Qed.

(* A regra de atribuição parece ''de trás para frente'' para quase todo mundo na 
primeira vez que a vê. Se ela ainda parecer confusa para você, pode ajudar pensar um 
pouco sobre regras alternativas ''para frente''. Aqui está uma que parece natural:

              	------------------------ (hoare_asgn_wrong)  
               {{ True }} X := a {{ X = a }} 
               
Dê um contraexemplo mostrando que essa regra está incorreta e use-o para completar a 
prova abaixo, mostrando que ele é realmente um contraexemplo. (Dica: a regra 
quantifica universalmente sobre a expressão aritmética a, então o seu contraexemplo 
precisa exibir um a para o qual a regra não funciona.) *)

Theorem hoare_asgn_wrong : exists a:aexp,
  ~ {{ True }} X := a {{ X = a }}.
Proof.
exists <{ X + 1 }>.
  intros Hc.
  unfold valid_hoare_triple in Hc.
  specialize (Hc empty_st (X !-> 1)).
  discriminate Hc.
  - apply E_Asgn. reflexivity.
  - apply I.
Qed.

(* Usando um parâmetro m (um número do Rocq) para lembrar o valor original de X, 
podemos definir uma regra de Hoare para atribuição que, intuitivamente, ''funciona 
para a frente'' em vez de para trás.

        ------------------------------------------------------------ (hoare_asgn_fwd)  
                      {{fun st => P st /\ st X = m}}	
                               X := a	
        {{fun st => P (X !-> m ; st) /\ st X = aeval (X !-> m ; st) a }}	
          
Observe que precisamos escrever a pós-condição na forma ''sem açúcar sintático'' 
(desugared), porque ela precisa falar sobre dois estados diferentes: usamos o valor 
original de X para reconstruir o estado st' antes de a atribuição acontecer. (Observe 
também que essa regra é mais complicada do que hoare_asgn!)

Prove que essa regra está correta. *)

Theorem hoare_asgn_fwd :
  forall (m:nat) (a:aexp) (P : Assertion),
  {{P /\ X = m}}
    X := a
  {{ $(fun st => (P (X !-> m ; st)
             /\ st X = aeval (X !-> m ; st) a)) }}.
Proof.
  intros m a P.
  unfold valid_hoare_triple.
  intros st st' H [HP Heq].
  inversion H; subst.
  simpl in Heq.
  split.
  - rewrite <- Heq.
    rewrite t_update_shadow.
    rewrite t_update_same.
    assumption.
  - rewrite <- Heq.
    rewrite t_update_shadow.
    rewrite t_update_same.
    apply t_update_eq.
Qed.

(* Outra forma de definir uma regra de atribuição para a frente é quantificar 
existencialmente sobre o valor anterior da variável atribuída. Prove que ela está 
correta. 

           ------------------------------------- (hoare_asgn_fwd_exists)  
                      {{fun st => P st}}	
                          X := a	
           {{fun st => exists m, P (X !-> m ; st) /\	
            st X = aeval (X !-> m ; st) a }} *)

Theorem hoare_asgn_fwd_exists :
  forall a (P : Assertion),
  {{ P }}
    X := a
  {{ $(fun st => exists m, P (X !-> m ; st) /\
                st X = aeval (X !-> m ; st) a) }}.
Proof.
  intros a P.
  unfold valid_hoare_triple.
  intros st st' H HP.
  inversion H; subst.
  exists (st X).
  split.
  - rewrite t_update_shadow.
    rewrite t_update_same.
    assumption.
  - rewrite t_update_shadow.
    rewrite t_update_same.
    apply t_update_eq.
Qed.

(*** Consequência ***)