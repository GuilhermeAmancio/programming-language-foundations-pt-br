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