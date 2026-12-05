(** * Imp: Programas Imperativos Simples *)

(** Neste capítulo, olhamos mais a sério para como usar o Rocq como
    ferramenta para estudar outras coisas.  Nosso estudo de caso é uma
    _linguagem de programação imperativa simples_ chamada Imp, que
    incorpora um pequeno fragmento central de linguagens convencionais
    como C e Java.

    Aqui está uma função matemática conhecida escrita em Imp.

       Z := X;
       Y := 1;
       while Z <> 0 do
         Y := Y * Z;
         Z := Z - 1
       end
*)

(** Aqui nos concentramos em definir a _sintaxe_ e a _semântica_ de
    Imp; mais adiante, em _Programming Language Foundations_ (_Software
    Foundations_, volume 2), desenvolvemos uma teoria de _equivalência
    de programas_ e introduzimos a _Lógica de Hoare_, uma lógica popular
    para raciocinar sobre programas imperativos. *)

Set Warnings "-notation-overridden".
From Stdlib Require Import Bool.
From Stdlib Require Import Init.Nat.
From Stdlib Require Import Arith.
From Stdlib Require Import EqNat. Import Nat.
From Stdlib Require Import Lia.
From Stdlib Require Import List. Import ListNotations.
From Stdlib Require Import Strings.String.
From PLF Require Import Maps.

(* ################################################################# *)
(** * Expressões Aritméticas e Booleanas *)

(** Vamos apresentar Imp em três partes: primeiro uma linguagem central
    de _expressões aritméticas e booleanas_, depois uma extensão delas
    com _variáveis_ e, por fim, uma linguagem de _comandos_ que inclui
    atribuição, condicionais, sequenciamento e laços. *)

(* ================================================================= *)
(** ** Sintaxe *)

Module AExp.

(** Estas duas definições especificam a _sintaxe abstrata_ das
    expressões aritméticas e booleanas. *)

Inductive aexp : Type :=
  | ANum (n : nat)
  | APlus (a1 a2 : aexp)
  | AMinus (a1 a2 : aexp)
  | AMult (a1 a2 : aexp).

Inductive bexp : Type :=
  | BTrue
  | BFalse
  | BEq (a1 a2 : aexp)
  | BNeq (a1 a2 : aexp)
  | BLe (a1 a2 : aexp)
  | BGt (a1 a2 : aexp)
  | BNot (b : bexp)
  | BAnd (b1 b2 : bexp).

(** Neste capítulo, vamos em geral omitir a tradução da sintaxe concreta
    que um programador de fato escreveria para essas árvores de sintaxe
    abstrata -- o processo que, por exemplo, traduziria a string
    ["1 + 2 * 3"] para a AST

      APlus (ANum 1) (AMult (ANum 2) (ANum 3)).

    O capítulo opcional [ImpParser] desenvolve um analisador léxico e
    sintático simples capaz de fazer essa tradução.  Você não precisa
    entender aquele capítulo para entender este, mas, se ainda não fez
    uma disciplina em que essas técnicas são abordadas (por exemplo, uma
    de compiladores), talvez queira dar uma olhada nele. *)

(** Para comparação, aqui está uma gramática BNF (Forma de Backus-Naur)
    convencional que define a mesma sintaxe abstrata:

    a := nat
        | a + a
        | a - a
        | a * a

    b := true
        | false
        | a = a
        | a <> a
        | a <= a
        | a > a
        | ~ b
        | b && b
*)

(** Comparada com a versão em Rocq acima...

       - A BNF é mais informal -- por exemplo, ela dá algumas sugestões
         sobre a sintaxe de superfície das expressões (como o fato de a
         adição ser escrita com um [+] infixo), mas deixa outros aspectos
         da análise léxica e sintática (como a precedência relativa de
         [+], [-] e [*], o uso de parênteses para agrupar subexpressões
         etc.) sem especificação.  Alguma informação adicional -- e
         inteligência humana -- seria necessária para transformar essa
         descrição em uma definição formal, por exemplo, para implementar
         um compilador.

         A versão em Rocq omite consistentemente toda essa informação e
         se concentra apenas na sintaxe abstrata.

       - Por outro lado, a versão BNF é mais leve e fácil de ler.  Sua
         informalidade a torna flexível, uma grande vantagem em situações
         como discussões no quadro, onde transmitir as ideias gerais é
         mais importante do que fixar com precisão cada detalhe.

         De fato, há dezenas de notações do tipo BNF, e as pessoas
         alternam livremente entre elas -- normalmente sem se dar ao
         trabalho de dizer qual tipo de BNF estão usando, porque não há
         necessidade: um entendimento informal aproximado é tudo o que
         importa.

    É bom estar à vontade com os dois tipos de notação: as informais,
    para a comunicação entre humanos, e as formais, para realizar
    implementações e provas. *)

(* ================================================================= *)
(** ** Avaliação *)

(** _Avaliar_ uma expressão aritmética produz um número. *)

Fixpoint aeval (a : aexp) : nat :=
  match a with
  | ANum n => n
  | APlus  a1 a2 => (aeval a1) + (aeval a2)
  | AMinus a1 a2 => (aeval a1) - (aeval a2)
  | AMult  a1 a2 => (aeval a1) * (aeval a2)
  end.

Example test_aeval1:
  aeval (APlus (ANum 2) (ANum 2)) = 4.
Proof. reflexivity. Qed.

(** Da mesma forma, avaliar uma expressão booleana produz um booleano. *)

Fixpoint beval (b : bexp) : bool :=
  match b with
  | BTrue       => true
  | BFalse      => false
  | BEq a1 a2   => (aeval a1) =? (aeval a2)
  | BNeq a1 a2  => negb ((aeval a1) =? (aeval a2))
  | BLe a1 a2   => (aeval a1) <=? (aeval a2)
  | BGt a1 a2   => negb ((aeval a1) <=? (aeval a2))
  | BNot b1     => negb (beval b1)
  | BAnd b1 b2  => andb (beval b1) (beval b2)
  end.

(* ================================================================= *)
(** ** Otimização *)

(** Ainda não definimos muita coisa, mas já podemos tirar algum proveito
    das definições.  Suponha que definimos uma função que recebe uma
    expressão aritmética e a simplifica um pouco, trocando toda
    ocorrência de [0 + e] (isto é, [(APlus (ANum 0) e]) por apenas
    [e]. *)

Fixpoint optimize_0plus (a:aexp) : aexp :=
  match a with
  | ANum n => ANum n
  | APlus (ANum 0) e2 => optimize_0plus e2
  | APlus  e1 e2 => APlus  (optimize_0plus e1) (optimize_0plus e2)
  | AMinus e1 e2 => AMinus (optimize_0plus e1) (optimize_0plus e2)
  | AMult  e1 e2 => AMult  (optimize_0plus e1) (optimize_0plus e2)
  end.

(** Para ganhar confiança de que nossa otimização está fazendo a coisa
    certa, podemos testá-la em alguns exemplos e ver se a saída parece
    correta. *)

Example test_optimize_0plus:
  optimize_0plus (APlus (ANum 2)
                        (APlus (ANum 0)
                               (APlus (ANum 0) (ANum 1))))
  = APlus (ANum 2) (ANum 1).
Proof. reflexivity. Qed.

(** Mas, se quisermos ter certeza de que a otimização está correta -- de
    que avaliar uma expressão otimizada _sempre_ dá o mesmo resultado que
    a original --, devemos provar isso! *)

Theorem optimize_0plus_sound: forall a,
  aeval (optimize_0plus a) = aeval a.
Proof.
  intros a. induction a.
  - (* ANum *) reflexivity.
  - (* APlus *) destruct a1 eqn:Ea1.
    + (* a1 = ANum n *) destruct n eqn:En.
      * (* n = 0 *)  simpl. apply IHa2.
      * (* n <> 0 *) simpl. rewrite IHa2. reflexivity.
    + (* a1 = APlus a1_1 a1_2 *)
      simpl. simpl in IHa1. rewrite IHa1.
      rewrite IHa2. reflexivity.
    + (* a1 = AMinus a1_1 a1_2 *)
      simpl. simpl in IHa1. rewrite IHa1.
      rewrite IHa2. reflexivity.
    + (* a1 = AMult a1_1 a1_2 *)
      simpl. simpl in IHa1. rewrite IHa1.
      rewrite IHa2. reflexivity.
  - (* AMinus *)
    simpl. rewrite IHa1. rewrite IHa2. reflexivity.
  - (* AMult *)
    simpl. rewrite IHa1. rewrite IHa2. reflexivity.  Qed.

(* ################################################################# *)
(** * Automação no Rocq *)

(** A quantidade de repetição nesta última prova é um pouco irritante.
    E, se a linguagem de expressões aritméticas ou a otimização cuja
    correção estamos provando fosse significativamente mais complexa,
    isso começaria a ser um problema de verdade.

    Até agora, fizemos todas as nossas provas usando apenas um punhado
    de táticas do Rocq, ignorando completamente seus poderosos recursos
    para construir partes de provas automaticamente.  Esta seção
    apresenta alguns desses recursos, e veremos mais nos próximos
    capítulos.  Acostumar-se com eles vai exigir alguma energia -- a
    automação do Rocq é uma ferramenta poderosa --, mas ela nos permitirá
    escalar nossos esforços para definições mais complexas e propriedades
    mais interessantes sem sermos soterrados por detalhes de baixo nível,
    chatos e repetitivos. *)

(* ================================================================= *)
(** ** Taticais *)

(** _Taticais_ (tacticals) é o termo do Rocq para táticas que recebem
    outras táticas como argumentos -- "táticas de ordem superior", se
    preferir.  *)

(* ----------------------------------------------------------------- *)
(** *** O Tatical [try] *)

(** Se [T] é uma tática, então [try T] é uma tática igual a [T], exceto
    que, se [T] falhar, [try T] não faz absolutamente nada _com sucesso_
    (em vez de falhar). *)
Theorem silly1 : forall (P : Prop), P -> P.
Proof.
  intros P HP.
  try reflexivity. (* Um [reflexivity] simples teria falhado. *)
  apply HP. (* Ainda podemos terminar a prova de outra forma. *)
Qed.

Theorem silly2 : forall ae, aeval ae = aeval ae.
Proof.
    try reflexivity. (* Isto apenas faz [reflexivity]. *)
Qed.

(** Não há muito motivo para usar [try] em provas completamente manuais
    como essas, mas ele é muito útil em provas automatizadas em conjunto
    com o tatical [;], que mostramos a seguir. *)

(* ----------------------------------------------------------------- *)
(** *** O Tatical [;] (Forma Simples) *)

(** Em sua forma mais comum, o tatical [;] recebe duas táticas como
    argumentos.  A tática composta [T;T'] primeiro executa [T] e depois
    executa [T'] em _cada subobjetivo_ gerado por [T]. *)

(** Por exemplo, considere o seguinte lema trivial: *)

Lemma foo : forall n, 0 <=? n = true.
Proof.
  intros.
  destruct n.
    (* Deixa dois subobjetivos, resolvidos de forma idêntica...  *)
    - (* n=0 *) simpl. reflexivity.
    - (* n=Sn' *) simpl. reflexivity.
Qed.

(** Podemos simplificar essa prova usando o tatical [;]: *)

Lemma foo' : forall n, 0 <=? n = true.
Proof.
  intros.
  (* faz [destruct] no objetivo atual *)
  destruct n;
  (* depois [simpl] em cada subobjetivo resultante *)
  simpl;
  (* e faz [reflexivity] em cada subobjetivo resultante *)
  reflexivity.
Qed.

(** Usando [try] e [;] juntos, podemos nos livrar da repetição na prova
    que estava nos incomodando há pouco. *)

Theorem optimize_0plus_sound': forall a,
  aeval (optimize_0plus a) = aeval a.
Proof.
  intros a.
  induction a;
    (* A maioria dos casos segue diretamente pela HI... *)
    try (simpl; rewrite IHa1; rewrite IHa2; reflexivity).
    (* ... mas os casos restantes -- ANum e APlus --
       são diferentes: *)
  - (* ANum *) reflexivity.
  - (* APlus *)
    destruct a1 eqn:Ea1;
      (* De novo, a maioria dos casos segue direto pela HI: *)
      try (simpl; simpl in IHa1; rewrite IHa1;
           rewrite IHa2; reflexivity).
    (* O caso interessante, no qual o [try...]
       não faz nada, é quando [e1 = ANum n]. Nesse
       caso, temos que fazer destruct em [n] (para ver se
       a otimização se aplica) e reescrever com a
       hipótese de indução. *)
    + (* a1 = ANum n *) destruct n eqn:En;
      simpl; rewrite IHa2; reflexivity.   Qed.

(** Especialistas em Rocq frequentemente usam esse idioma
    "[...; try... ]" depois de uma tática como [induction] para resolver
    muitos casos semelhantes de uma só vez.  De fato, essa prática tem um
    análogo em provas informais.  Por exemplo, aqui está uma prova
    informal do teorema de otimização que acompanha a estrutura da prova
    formal:

    _Teorema_: Para toda expressão aritmética [a],

       aeval (optimize_0plus a) = aeval a.

    _Prova_: Por indução em [a].  A maioria dos casos segue diretamente
    da HI.  Os casos restantes são os seguintes:

      - Suponha [a = ANum n] para algum [n].  Devemos mostrar

          aeval (optimize_0plus (ANum n)) = aeval (ANum n).

        Isso é imediato pela definição de [optimize_0plus].

      - Suponha [a = APlus a1 a2] para alguns [a1] e [a2].  Devemos
        mostrar

          aeval (optimize_0plus (APlus a1 a2)) = aeval (APlus a1 a2).

        Considere as formas possíveis de [a1].  Para a maioria delas,
        [optimize_0plus] simplesmente chama a si mesma recursivamente nas
        subexpressões e reconstrói uma nova expressão da mesma forma que
        [a1]; nesses casos, o resultado segue diretamente da HI.

        O caso interessante é quando [a1 = ANum n] para algum [n].  Se
        [n = 0], então

          optimize_0plus (APlus a1 a2) = optimize_0plus a2

        e a HI para [a2] é exatamente o que precisamos.  Por outro lado,
        se [n = S n'] para algum [n'], então novamente [optimize_0plus]
        apenas chama a si mesma recursivamente, e o resultado segue da
        HI.  [] *)

(** No entanto, essa prova ainda pode ser melhorada: o primeiro caso
    (para [a = ANum n]) é muito trivial -- ainda mais trivial do que os
    casos que dissemos seguir simplesmente da HI --, mas escolhemos
    escrevê-lo por extenso.  Seria melhor e mais claro removê-lo e apenas
    dizer, no início: "A maioria dos casos é imediata ou direta pela HI.
    O único caso interessante é o de [APlus]..."  Podemos fazer a mesma
    melhoria na prova formal.  Veja como fica: *)

Theorem optimize_0plus_sound'': forall a,
  aeval (optimize_0plus a) = aeval a.
Proof.
  intros a.
  induction a;
    (* A maioria dos casos segue diretamente pela HI *)
    try (simpl; rewrite IHa1; rewrite IHa2; reflexivity);
    (* ... ou é imediata por definição *)
    try reflexivity.
  (* O caso interessante é quando a = APlus a1 a2. *)
  - (* APlus *)
    destruct a1; try (simpl; simpl in IHa1; rewrite IHa1;
                      rewrite IHa2; reflexivity).
    + (* a1 = ANum n *) destruct n;
      simpl; rewrite IHa2; reflexivity. Qed.

(* ----------------------------------------------------------------- *)
(** *** O Tatical [;] (Forma Geral) *)

(** O tatical [;] também tem uma forma mais geral que o simples [T;T']
    que vimos acima.  Se [T], [T1], ..., [Tn] são táticas, então

      T; [T1 | T2 | ... | Tn]

    é uma tática que primeiro executa [T] e depois executa [T1] no
    primeiro subobjetivo gerado por [T], executa [T2] no segundo
    subobjetivo, e assim por diante.

    Portanto, [T;T'] é apenas uma notação especial para o caso em que
    todos os [Ti] são a mesma tática; isto é, [T;T'] é uma abreviação
    de:

      T; [T' | T' | ... | T']
*)

(* ----------------------------------------------------------------- *)
(** *** O Tatical [repeat] *)

(** O tatical [repeat] recebe outra tática e continua aplicando-a até
    que ela falhe ou até que tenha sucesso sem fazer nenhum progresso.

    Aqui está um exemplo que prova que [10] está em uma lista longa
    usando [repeat]. *)

Theorem In10 : In 10 [1;2;3;4;5;6;7;8;9;10].
Proof.
  repeat (try (left; reflexivity); right).
Qed.

(** A tática [repeat T] nunca falha: se a tática [T] não se aplica ao
    objetivo original, então repeat _tem sucesso_ sem alterar o objetivo
    (isto é, repete zero vezes). *)

Theorem In10' : In 10 [1;2;3;4;5;6;7;8;9;10].
Proof.
  repeat simpl.
  repeat (left; reflexivity).
  repeat (right; try (left; reflexivity)).
Qed.

(** A tática [repeat T] não tem nenhum limite superior para o número de
    vezes que aplica [T].  Se [T] é uma tática que _sempre_ tem sucesso
    (e faz progresso), então repeat [T] entrará em laço infinito. *)

Theorem repeat_loop : forall (m n : nat),
  m + n = n + m.
Proof.
  intros m n.
  (* Descomente a próxima linha para ver o laço infinito acontecer.  Você
     então precisará interromper o Rocq para que ele volte a responder.
     (No Proof General, [C-c C-c] faz isso.) *)
  (* repeat rewrite Nat.add_comm. *)
Admitted.

(** Espere -- acabamos de escrever um laço infinito em Rocq?!?!

    Mais ou menos.

    Embora a avaliação na linguagem de termos do Rocq, a Gallina, tenha
    término garantido, a avaliação de _táticas_ não tem.  Isso não afeta
    a consistência lógica do Rocq, porém, já que o papel de [repeat] e de
    outras táticas é guiar o Rocq na construção de provas; se o processo
    de construção diverge (isto é, não termina), isso significa apenas
    que não conseguimos construir prova alguma, não que construímos uma
    prova ruim. *)

(** **** Exercício: 3 estrelas, padrão (optimize_0plus_b_sound)

    Como a transformação [optimize_0plus] não muda o valor de [aexp]s,
    devemos poder aplicá-la a todas as [aexp]s que aparecem em uma [bexp]
    sem mudar o valor da [bexp].  Escreva uma função que faça essa
    transformação em [bexp]s e prove que ela é correta.  Use os taticais
    que acabamos de ver para deixar a prova o mais curta e elegante
    possível. *)

Fixpoint optimize_0plus_b (b : bexp) : bexp
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

Example optimize_0plus_b_test1:
  optimize_0plus_b (BNot (BGt (APlus (ANum 0) (ANum 4)) (ANum 8))) =
                   (BNot (BGt (ANum 4) (ANum 8))).
Proof. (* FILL IN HERE *) Admitted.

Example optimize_0plus_b_test2:
  optimize_0plus_b (BAnd (BLe (APlus (ANum 0) (ANum 4)) (ANum 5)) BTrue) =
                   (BAnd (BLe (ANum 4) (ANum 5)) BTrue).
Proof. (* FILL IN HERE *) Admitted.

Theorem optimize_0plus_b_sound : forall b,
  beval (optimize_0plus_b b) = beval b.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercício: 4 estrelas, padrão, opcional (optimize)

    _Exercício de projeto_: A otimização implementada pela nossa função
    [optimize_0plus] é apenas uma de muitas otimizações possíveis em
    expressões aritméticas e booleanas.  Escreva um otimizador mais
    sofisticado e prove que ele é correto.  (Provavelmente será mais
    fácil começar pequeno -- adicione apenas uma única otimização simples
    e sua prova de correção -- e evoluir incrementalmente para algo mais
    interessante.)  *)

(* FILL IN HERE

    [] *)

(* ================================================================= *)
(** ** Definindo Novas Táticas *)

(** O Rocq também oferece recursos para "programar" em scripts de
    táticas.

    O idioma [Ltac] ilustrado abaixo oferece uma forma prática de definir
    "táticas abreviadas" que agrupam várias táticas em um único comando.

    Ltac também inclui casamento de padrões sintático sobre o objetivo e
    o contexto, além de recursos gerais de programação.

    Ela é útil para automação de provas, e há vários idiomas para
    programar com Ltac. Como é um estilo de linguagem que você talvez não
    tenha visto antes, uma boa referência é o livro "Certified
    Programming with dependent types" [CPDT], que é mais avançado do que
    o que precisaremos neste curso, mas é considerado por muitos a melhor
    referência para programação em Ltac.

    Apenas para referência futura: o Rocq oferece duas outras formas de
    definir novas táticas.  Há um comando [Tactic Notation] que permite
    definir novas táticas com controle personalizado sobre sua sintaxe
    concreta. E há também uma API de baixo nível que pode ser usada para
    construir táticas que manipulam diretamente as estruturas internas do
    Rocq.  Não precisaremos de nenhuma delas por enquanto.

    Aqui está um exemplo de script [Ltac] chamado [invert]. *)

Ltac invert H :=
  inversion H; subst; clear H.

(** Isso define uma nova tática chamada [invert] que recebe uma hipótese
    [H] como argumento e executa a sequência de comandos
    [inversion H; subst; clear H]. Isso nos dá uma forma rápida de fazer
    inversão em evidências e construtores, reescrever com as equações
    geradas e remover a hipótese redundante no final. *)

Lemma invert_example1: forall {a b c: nat}, [a ;b] = [a;c] -> b = c.
  intros.
  invert H.
  reflexivity.
Qed.

(* ================================================================= *)
(** ** A Tática [lia] *)

(** A tática [lia] implementa um procedimento de decisão para aritmética
    linear inteira, um subconjunto da lógica proposicional e da
    aritmética.

    Se o objetivo é uma fórmula universalmente quantificada composta de

      - constantes numéricas, adição ([+] e [S]), subtração ([-] e
        [pred]) e multiplicação por constantes (é isso que a torna
        aritmética de Presburger),

      - igualdade ([=] e [<>]) e ordenação ([<=] e [>]), e

      - os conectivos lógicos [/\], [\/], [~] e [->],

    então invocar [lia] ou resolverá o objetivo ou falhará, o que
    significa que o objetivo é de fato falso.  (Se o objetivo _não_ for
    dessa forma, [lia] falhará.) *)

Example silly_presburger_example : forall m n o p,
  m + n <= n + o /\ o + 3 = p + 3 ->
  m <= p.
Proof.
  intros. lia.
Qed.

Example add_comm__lia : forall m n,
    m + n = n + m.
Proof.
  intros. lia.
Qed.

Example add_assoc__lia : forall m n p,
    m + (n + p) = m + n + p.
Proof.
  intros. lia.
Qed.

(** (Note o [From Stdlib Require Import Lia.] no início deste arquivo,
    que torna [lia] disponível.) *)

(* ================================================================= *)
(** ** Mais Algumas Táticas Úteis *)

(** Por fim, aqui estão algumas táticas diversas que você pode achar
    convenientes.

     - [clear H]: Apaga a hipótese [H] do contexto.

     - [subst x]: Dada uma variável [x], encontra uma suposição [x = e]
       ou [e = x] no contexto, substitui [x] por [e] em todo o contexto e
       no objetivo atual, e apaga a suposição.

     - [subst]: Elimina por substituição _todas_ as suposições da forma
       [x = e] ou [e = x] (onde [x] é uma variável).

     - [rename... into...]: Muda o nome de uma hipótese no contexto da
       prova.  Por exemplo, se o contexto inclui uma variável chamada
       [x], então [rename x into y] mudará todas as ocorrências de [x]
       para [y].

     - [assumption]: Tenta encontrar no contexto uma hipótese [H] que
       corresponda exatamente ao objetivo; se encontrar, resolve o
       objetivo.

     - [contradiction]: Tenta encontrar no contexto uma hipótese [H] que
       seja logicamente equivalente a [False].  Se encontrar, resolve o
       objetivo.

     - [constructor]: Tenta encontrar um construtor [c] (de alguma
       definição [Inductive] no ambiente atual) que possa ser aplicado
       para resolver o objetivo atual.  Se encontrar, comporta-se como
       [apply c].

    Veremos exemplos de todas elas ao longo do caminho. *)

(* ################################################################# *)
(** * Avaliação como Relação *)

(** Apresentamos [aeval] e [beval] como funções definidas por
    [Fixpoint]s.  Outra forma de pensar sobre avaliação -- muitas vezes
    mais flexível -- é como uma _relação_ entre expressões e seus
    valores.  Essa perspectiva leva a definições [Inductive] como as
    seguintes... *)

Module aevalR_first_try.

Inductive aevalR : aexp -> nat -> Prop :=
  | E_ANum (n : nat) :
      aevalR (ANum n) n
  | E_APlus (e1 e2 : aexp) (n1 n2 : nat) :
      aevalR e1 n1 ->
      aevalR e2 n2 ->
      aevalR (APlus e1 e2) (n1 + n2)
  | E_AMinus (e1 e2 : aexp) (n1 n2 : nat) :
      aevalR e1 n1 ->
      aevalR e2 n2 ->
      aevalR (AMinus e1 e2) (n1 - n2)
  | E_AMult (e1 e2 : aexp) (n1 n2 : nat) :
      aevalR e1 n1 ->
      aevalR e2 n2 ->
      aevalR (AMult e1 e2) (n1 * n2).

Module HypothesisNames.

(** Um pequeno aparte sobre notação. Também poderíamos escrever a
    definição de [aevalR] da seguinte forma, com nomes explícitos para as
    hipóteses em cada caso: *)

Inductive aevalR : aexp -> nat -> Prop :=
  | E_ANum (n : nat) :
      aevalR (ANum n) n
  | E_APlus (e1 e2 : aexp) (n1 n2 : nat)
      (H1 : aevalR e1 n1)
      (H2 : aevalR e2 n2) :
      aevalR (APlus e1 e2) (n1 + n2)
  | E_AMinus (e1 e2 : aexp) (n1 n2 : nat)
      (H1 : aevalR e1 n1)
      (H2 : aevalR e2 n2) :
      aevalR (AMinus e1 e2) (n1 - n2)
  | E_AMult (e1 e2 : aexp) (n1 n2 : nat)
      (H1 : aevalR e1 n1)
      (H2 : aevalR e2 n2) :
      aevalR (AMult e1 e2) (n1 * n2).

(** Esse estilo nos dá mais controle sobre os nomes que o Rocq escolhe
    durante provas envolvendo [aevalR], ao custo de tornar a definição um
    pouco mais verbosa. *)

End HypothesisNames.

(** Será conveniente ter uma notação infixa para [aevalR].  Escreveremos
    [e ==> n] para significar que a expressão aritmética [e] é avaliada
    para o valor [n]. *)

Notation "e '==>' n"
         := (aevalR e n)
            (at level 90, left associativity)
         : type_scope.

End aevalR_first_try.

(** Como vimos em nosso estudo de caso de expressões regulares no
    capítulo [IndProp], o Rocq oferece uma forma de usar essa notação na
    própria definição de [aevalR]. *)

Reserved Notation "e '==>' n" (at level 90, left associativity).

Inductive aevalR : aexp -> nat -> Prop :=
  | E_ANum (n : nat) :
      (ANum n) ==> n
  | E_APlus (e1 e2 : aexp) (n1 n2 : nat) :
      (e1 ==> n1) ->
      (e2 ==> n2) ->
      (APlus e1 e2)  ==> (n1 + n2)
  | E_AMinus (e1 e2 : aexp) (n1 n2 : nat) :
      (e1 ==> n1) ->
      (e2 ==> n2) ->
      (AMinus e1 e2) ==> (n1 - n2)
  | E_AMult (e1 e2 : aexp) (n1 n2 : nat) :
      (e1 ==> n1) ->
      (e2 ==> n2) ->
      (AMult e1 e2)  ==> (n1 * n2)

  where "e '==>' n" := (aevalR e n) : type_scope.

(* ================================================================= *)
(** ** Notação de Regras de Inferência *)

(** Em discussões informais, é conveniente escrever as regras de
    [aevalR] e de relações semelhantes na forma gráfica, mais legível, de
    _regras de inferência_, em que as premissas acima da linha justificam
    a conclusão abaixo da linha.

    Por exemplo, o construtor [E_APlus]...

      | E_APlus : forall (e1 e2 : aexp) (n1 n2 : nat),
          aevalR e1 n1 ->
          aevalR e2 n2 ->
          aevalR (APlus e1 e2) (n1 + n2)

    ...pode ser escrito assim como regra de inferência:

                               e1 ==> n1
                               e2 ==> n2
                         --------------------                (E_APlus)
                         APlus e1 e2 ==> n1+n2
*)

(** Formalmente, não há nada de profundo nas regras de inferência: elas
    são apenas implicações.

    Você pode ler o nome da regra à direita como o nome do construtor e
    ler cada quebra de linha entre as premissas acima da linha (bem como
    a própria linha) como [->].

    Todas as variáveis mencionadas na regra ([e1], [n1] etc.) são
    implicitamente ligadas por quantificadores universais no início.
    (Essas variáveis costumam ser chamadas de _metavariáveis_, para
    distingui-las das variáveis da linguagem que estamos definindo.  No
    momento, nossas expressões aritméticas não incluem variáveis, mas
    logo vamos adicioná-las.)

    Entende-se que todo o conjunto de regras está envolvido em uma
    declaração [Inductive].  Em prosa informal, isso às vezes é indicado
    dizendo algo como "Seja [aevalR] a menor relação fechada sob as
    seguintes regras...". *)

(** Por exemplo, poderíamos definir [==>] como a menor relação fechada
    sob estas regras:

                             -----------                               (E_ANum)
                             ANum n ==> n

                               e1 ==> n1
                               e2 ==> n2
                         --------------------                         (E_APlus)
                         APlus e1 e2 ==> n1+n2

                               e1 ==> n1
                               e2 ==> n2
                        ---------------------                        (E_AMinus)
                        AMinus e1 e2 ==> n1-n2

                               e1 ==> n1
                               e2 ==> n2
                         --------------------                         (E_AMult)
                         AMult e1 e2 ==> n1*n2
*)

(** **** Exercício: 1 estrela, padrão, opcional (beval_rules)

    Aqui está, novamente, a definição em Rocq da função [beval]:

  Fixpoint beval (e : bexp) : bool :=
    match e with
    | BTrue       => true
    | BFalse      => false
    | BEq a1 a2   => (aeval a1) =? (aeval a2)
    | BNeq a1 a2  => negb ((aeval a1) =? (aeval a2))
    | BLe a1 a2   => (aeval a1) <=? (aeval a2)
    | BGt a1 a2   => negb ((aeval a1) <=? (aeval a2))
    | BNot b      => negb (beval b)
    | BAnd b1 b2  => andb (beval b1) (beval b2)
    end.

    Escreva uma definição correspondente da avaliação booleana como uma
    relação (em notação de regras de inferência). *)
(* FILL IN HERE *)

(* Do not modify the following line: *)
Definition manual_grade_for_beval_rules : option (nat*string) := None.
(** [] *)

(* ================================================================= *)
(** ** Equivalência das Definições *)

(** É simples provar que as definições relacional e funcional da
    avaliação concordam: *)

Theorem aevalR_iff_aeval : forall a n,
  (a ==> n) <-> aeval a = n.
Proof.
  split.
  - (* -> *)
    intros H.
    induction H; simpl.
    + (* E_ANum *)
      reflexivity.
    + (* E_APlus *)
      rewrite IHaevalR1.  rewrite IHaevalR2.  reflexivity.
    + (* E_AMinus *)
      rewrite IHaevalR1.  rewrite IHaevalR2.  reflexivity.
    + (* E_AMult *)
      rewrite IHaevalR1.  rewrite IHaevalR2.  reflexivity.
  - (* <- *)
    generalize dependent n.
    induction a;
       simpl; intros; subst.
    + (* ANum *)
      apply E_ANum.
    + (* APlus *)
      apply E_APlus.
      * apply IHa1. reflexivity.
      * apply IHa2. reflexivity.
    + (* AMinus *)
      apply E_AMinus.
      * apply IHa1. reflexivity.
      * apply IHa2. reflexivity.
    + (* AMult *)
      apply E_AMult.
      * apply IHa1. reflexivity.
      * apply IHa2. reflexivity.
Qed.

(** Novamente, podemos encurtar bastante a prova usando alguns
    taticais. *)

Theorem aevalR_iff_aeval' : forall a n,
  (a ==> n) <-> aeval a = n.
Proof.
  (* WORKED IN CLASS *)
  split.
  - (* -> *)
    intros H; induction H; subst; reflexivity.
  - (* <- *)
    generalize dependent n.
    induction a; simpl; intros; subst; constructor;
       try apply IHa1; try apply IHa2; reflexivity.
Qed.

(** **** Exercício: 3 estrelas, padrão (bevalR)

    Escreva uma relação [bevalR] no mesmo estilo de [aevalR] e prove que
    ela é equivalente a [beval]. *)

Reserved Notation "e '==>b' b" (at level 90, left associativity).
Inductive bevalR: bexp -> bool -> Prop :=
(* FILL IN HERE *)
where "e '==>b' b" := (bevalR e b) : type_scope
.

Lemma bevalR_iff_beval : forall b bv,
  b ==>b bv <-> beval b = bv.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

End AExp.

(* ================================================================= *)
(** ** Definições Computacionais vs. Relacionais *)

(** Para as definições de avaliação de expressões aritméticas e
    booleanas, a escolha entre usar definições funcionais ou relacionais
    é principalmente uma questão de gosto: das duas formas funciona bem.

    Porém, há muitas situações em que definições relacionais de avaliação
    funcionam muito melhor do que as funcionais.  *)

Module aevalR_division.

(** Por exemplo, suponha que quiséssemos estender as operações
    aritméticas com divisão: *)

Inductive aexp : Type :=
  | ANum (n : nat)
  | APlus (a1 a2 : aexp)
  | AMinus (a1 a2 : aexp)
  | AMult (a1 a2 : aexp)
  | ADiv (a1 a2 : aexp).         (* <--- NOVO *)

(** Estender a definição de [aeval] para tratar essa nova operação não
    seria simples (o que deveríamos retornar como resultado de
    [ADiv (ANum 5) (ANum 0)]?).  Mas estender [aevalR] é muito fácil. *)

Reserved Notation "e '==>' n"
                  (at level 90, left associativity).

Inductive aevalR : aexp -> nat -> Prop :=
  | E_ANum (n : nat) :
      (ANum n) ==> n
  | E_APlus (a1 a2 : aexp) (n1 n2 : nat) :
      (a1 ==> n1) -> (a2 ==> n2) -> (APlus a1 a2) ==> (n1 + n2)
  | E_AMinus (a1 a2 : aexp) (n1 n2 : nat) :
      (a1 ==> n1) -> (a2 ==> n2) -> (AMinus a1 a2) ==> (n1 - n2)
  | E_AMult (a1 a2 : aexp) (n1 n2 : nat) :
      (a1 ==> n1) -> (a2 ==> n2) -> (AMult a1 a2) ==> (n1 * n2)
  | E_ADiv (a1 a2 : aexp) (n1 n2 n3 : nat) :          (* <----- NOVO *)
      (a1 ==> n1) -> (a2 ==> n2) -> (n2 > 0) ->
      (mult n2 n3 = n1) -> (ADiv a1 a2) ==> n3

where "a '==>' n" := (aevalR a n) : type_scope.

(** Note que essa relação de avaliação corresponde a uma função
    _parcial_: há algumas entradas para as quais ela não especifica uma
    saída. *)

End aevalR_division.

Module aevalR_extended.

(** Ou suponha que queremos estender as operações aritméticas com um
    gerador não determinístico de números [any] que, quando avaliado,
    pode produzir qualquer número.

    (Note que isso não é o mesmo que fazer uma escolha _probabilística_
    entre todos os números possíveis -- não estamos especificando nenhuma
    distribuição de probabilidade particular para os resultados, apenas
    dizendo quais resultados são _possíveis_.) *)

Reserved Notation "e '==>' n" (at level 90, left associativity).

Inductive aexp : Type :=
  | AAny                           (* <--- NOVO *)
  | ANum (n : nat)
  | APlus (a1 a2 : aexp)
  | AMinus (a1 a2 : aexp)
  | AMult (a1 a2 : aexp).

(** Novamente, estender [aeval] seria complicado, já que agora a
    avaliação _não_ é uma função determinística de expressões para
    números; mas estender [aevalR] não é problema... *)

Inductive aevalR : aexp -> nat -> Prop :=
  | E_Any (n : nat) :
      AAny ==> n                        (* <--- NOVO *)
  | E_ANum (n : nat) :
      (ANum n) ==> n
  | E_APlus (a1 a2 : aexp) (n1 n2 : nat) :
      (a1 ==> n1) -> (a2 ==> n2) -> (APlus a1 a2) ==> (n1 + n2)
  | E_AMinus (a1 a2 : aexp) (n1 n2 : nat) :
      (a1 ==> n1) -> (a2 ==> n2) -> (AMinus a1 a2) ==> (n1 - n2)
  | E_AMult (a1 a2 : aexp) (n1 n2 : nat) :
      (a1 ==> n1) -> (a2 ==> n2) -> (AMult a1 a2) ==> (n1 * n2)

where "a '==>' n" := (aevalR a n) : type_scope.

End aevalR_extended.

(** A esta altura você pode estar se perguntando: qual desses estilos
    devo usar por padrão?

    Nos exemplos que acabamos de ver, as definições relacionais se
    mostraram mais úteis que as funcionais.  Para situações como essas,
    em que o que está sendo definido não é fácil de expressar como uma
    função, ou de fato _não_ é uma função, não há escolha de verdade.
    Mas e quando os dois estilos são viáveis?

    Um ponto a favor das definições relacionais é que elas podem ser mais
    elegantes e fáceis de entender.

    Outro é que o Rocq gera automaticamente bons princípios de inversão e
    indução a partir de definições [Inductive].

    Por outro lado, definições funcionais muitas vezes podem ser mais
    convenientes:
     - Funções são automaticamente determinísticas e totais; para uma
       definição relacional, temos que _provar_ essas propriedades
       explicitamente se precisarmos delas.
     - Com funções, também podemos aproveitar o mecanismo de computação
       do Rocq para simplificar expressões durante as provas.

    Além disso, funções podem ser diretamente "extraídas" de Gallina para
    código executável em OCaml ou Haskell.

    No fim das contas, a escolha muitas vezes se resume aos detalhes de
    uma situação particular ou simplesmente a uma questão de gosto.  De
    fato, em grandes desenvolvimentos em Rocq, é comum ver uma definição
    dada _tanto_ no estilo funcional quanto no relacional, mais um lema
    afirmando que as duas coincidem, permitindo que provas posteriores
    alternem livremente entre um ponto de vista e outro. *)

(* ################################################################# *)
(** * Expressões com Variáveis *)

(** Vamos voltar à definição de Imp, onde a próxima coisa que precisamos
    fazer é enriquecer nossas expressões aritméticas e booleanas com
    variáveis.

    Para manter as coisas simples, vamos supor que todas as variáveis são
    globais e que armazenam apenas números. *)

(* ================================================================= *)
(** ** Estados *)

(** Como vamos querer consultar variáveis para descobrir seus valores
    atuais, usaremos os mapas totais do capítulo [Maps].

    Um _estado da máquina_ (ou apenas _estado_) representa os valores
    atuais de todas as variáveis em algum ponto da execução de um
    programa. *)

(** Por simplicidade, supomos que o estado é definido para _todas_ as
    variáveis, mesmo que qualquer programa só consiga mencionar um número
    finito delas.  Como cada variável armazena um número natural, podemos
    representar o estado como um mapa total de strings (nomes de
    variáveis) para [nat], e usaremos [0] como valor padrão na
    memória. *)

Definition state := total_map nat.

(* ================================================================= *)
(** ** Sintaxe  *)

(** Podemos adicionar variáveis às expressões aritméticas que tínhamos
    antes simplesmente incluindo mais um construtor: *)

Inductive aexp : Type :=
  | ANum (n : nat)
  | AId (x : string)              (* <--- NOVO *)
  | APlus (a1 a2 : aexp)
  | AMinus (a1 a2 : aexp)
  | AMult (a1 a2 : aexp).

(** Definir alguns nomes de variáveis como abreviações notacionais vai
    deixar os exemplos mais fáceis de ler: *)

Definition W : string := "W".
Definition X : string := "X".
Definition Y : string := "Y".
Definition Z : string := "Z".

(** (Essa convenção para nomear variáveis de programa ([X], [Y], [Z])
    conflita um pouco com nosso uso anterior de letras maiúsculas para
    tipos.  Como não estamos usando muito polimorfismo nos capítulos
    dedicados a Imp, essa sobrecarga não deve causar confusão.) *)

(** A definição de [bexp] não muda (exceto que agora se refere às novas
    [aexp]s): *)

Inductive bexp : Type :=
  | BTrue
  | BFalse
  | BEq (a1 a2 : aexp)
  | BNeq (a1 a2 : aexp)
  | BLe (a1 a2 : aexp)
  | BGt (a1 a2 : aexp)
  | BNot (b : bexp)
  | BAnd (b1 b2 : bexp).

(* ================================================================= *)
(** ** Notações *)

(** Para tornar os programas Imp mais fáceis de ler e escrever,
    introduzimos algumas notações e coerções implícitas.  *)

(** Você não precisa entender exatamente o que essas declarações fazem.

    Resumidamente, porém:
       - A declaração [Coercion] estipula que uma função (ou construtor)
         pode ser usada implicitamente pelo sistema de tipos para
         converter um valor do tipo de entrada em um valor do tipo de
         saída.  Por exemplo, a declaração de coerção para [AId] nos
         permite usar strings simples quando uma [aexp] é esperada; a
         string será implicitamente envolvida com [AId].
       - [Declare Custom Entry com] diz ao Rocq para criar uma nova
         "gramática personalizada" para analisar expressões e programas
         Imp. A primeira declaração de notação depois disso diz ao Rocq
         que tudo entre [<{] e [}>] deve ser analisado usando a gramática
         de Imp. Novamente, não é necessário entender os detalhes, mas é
         importante reconhecer que estamos definindo _novas_
         interpretações para alguns operadores familiares como [+], [-],
         [*], [=], [<=] etc., quando eles ocorrem entre [<{] e [}>]. *)

Coercion AId : string >-> aexp.
Coercion ANum : nat >-> aexp.

Declare Custom Entry com.
Declare Scope com_scope.

Notation "<{ e }>" := e
  (e custom com, format "'[hv' <{ '/  ' '[v' e ']' '/' }> ']'") : com_scope.

Notation "( x )" := x (in custom com, x at level 99).
Notation "x" := x (in custom com at level 0, x constr at level 0).

Notation "f x .. y" := (.. (f x) .. y)
                  (in custom com at level 0, only parsing,
                  f constr at level 0, x constr at level 1,
                      y constr at level 1).
Notation "x + y"   := (APlus x y) (in custom com at level 50, left associativity).
Notation "x - y"   := (AMinus x y) (in custom com at level 50, left associativity).
Notation "x * y"   := (AMult x y) (in custom com at level 40, left associativity).
Notation "'true'"  := true (at level 1).
Notation "'true'"  := BTrue (in custom com at level 0).
Notation "'false'" := false (at level 1).
Notation "'false'" := BFalse (in custom com at level 0).
Notation "x <= y"  := (BLe x y) (in custom com at level 70, no associativity).
Notation "x > y"   := (BGt x y) (in custom com at level 70, no associativity).
Notation "x = y"   := (BEq x y) (in custom com at level 70, no associativity).
Notation "x <> y"  := (BNeq x y) (in custom com at level 70, no associativity).
Notation "x && y"  := (BAnd x y) (in custom com at level 80, left associativity).
Notation "'~' b"   := (BNot b) (in custom com at level 75, right associativity).

Open Scope com_scope.

(** Agora podemos escrever [3 + (X * 2)] em vez de
    [APlus 3 (AMult X 2)], e [true && ~(X <= 4)] em vez de
    [BAnd true (BNot (BLe X 4))]. *)

Definition example_aexp : aexp := <{ 3 + (X * 2) }>.
Definition example_bexp : bexp := <{ true && ~(X <= 4) }>.

(* ================================================================= *)
(** ** Avaliação *)

(** Os avaliadores aritmético e booleano agora precisam ser estendidos
    para tratar variáveis da maneira óbvia, recebendo um estado [st] como
    argumento extra: *)

Fixpoint aeval (st : state) (* <--- NOVO *)
               (a : aexp) : nat :=
  match a with
  | ANum n => n
  | AId x => st x                                (* <--- NOVO *)
  | <{a1 + a2}> => (aeval st a1) + (aeval st a2)
  | <{a1 - a2}> => (aeval st a1) - (aeval st a2)
  | <{a1 * a2}> => (aeval st a1) * (aeval st a2)
  end.

Fixpoint beval (st : state) (* <--- NOVO *)
               (b : bexp) : bool :=
  match b with
  | <{true}>      => true
  | <{false}>     => false
  | <{a1 = a2}>   => (aeval st a1) =? (aeval st a2)
  | <{a1 <> a2}>  => negb ((aeval st a1) =? (aeval st a2))
  | <{a1 <= a2}>  => (aeval st a1) <=? (aeval st a2)
  | <{a1 > a2}>   => negb ((aeval st a1) <=? (aeval st a2))
  | <{~ b1}>      => negb (beval st b1)
  | <{b1 && b2}>  => andb (beval st b1) (beval st b2)
  end.

(** Podemos usar nossa notação de mapas totais no caso específico dos
    estados -- isto é, escrevemos o estado vazio como [(__ !-> 0)]. *)

Definition empty_st := (__ !-> 0).

(** Também podemos adicionar uma notação para um "estado unitário", com
    apenas uma variável ligada a um valor. *)
Notation "x '!->' v" := (x !-> v ; empty_st) (at level 100, right associativity).

Example aexp1 :
    aeval (X !-> 5) <{ 3 + (X * 2) }>
  = 13.
Proof. reflexivity. Qed.
Example aexp2 :
    aeval (X !-> 5 ; Y !-> 4) <{ Z + (X * Y) }>
  = 20.
Proof. reflexivity. Qed.

Example bexp1 :
    beval (X !-> 5) <{ true && ~(X <= 4) }>
  = true.
Proof. reflexivity. Qed.

(* ################################################################# *)
(** * Comandos *)

(** Agora estamos prontos para definir a sintaxe e o comportamento dos
    _comandos_ (ou _instruções_) de Imp. *)

(* ================================================================= *)
(** ** Sintaxe *)

(** Informalmente, os comandos [c] são descritos pela seguinte gramática
    BNF.

     c := skip
        | x := a
        | c ; c
        | if b then c else c end
        | while b do c end
*)

(** Aqui está a definição formal da sintaxe abstrata dos comandos: *)

Inductive com : Type :=
  | CSkip
  | CAsgn (x : string) (a : aexp)
  | CSeq (c1 c2 : com)
  | CIf (b : bexp) (c1 c2 : com)
  | CWhile (b : bexp) (c : com).

(** Como fizemos com as expressões, podemos usar algumas declarações
    [Notation] para tornar a leitura e a escrita de programas Imp mais
    convenientes. *)

Notation "'skip'"  := CSkip
  (in custom com at level 0) : com_scope.
Notation "x := y"  := (CAsgn x y)
  (in custom com at level 0, x constr at level 0, y at level 85, no associativity,
    format "x  :=  y") : com_scope.
Notation "x ; y" := (CSeq x y)
  (in custom com at level 90,
    right associativity,
    format "'[v' x ; '/' y ']'") : com_scope.
Notation "'if' x 'then' y 'else' z 'end'" := (CIf x y z)
  (in custom com at level 89, x at level 99, y at level 99, z at level 99,
    format "'[v' 'if'  x  'then' '/  ' y '/' 'else' '/  ' z '/' 'end' ']'") : com_scope.
Notation "'while' x 'do' y 'end'" := (CWhile x y)
  (in custom com at level 89, x at level 99, y at level 99,
    format "'[v' 'while'  x  'do' '/  ' y '/' 'end' ']'") : com_scope.

(** Por exemplo, aqui está a função fatorial novamente, escrita como uma
    definição formal em Rocq.  Quando este comando termina, a variável
    [Y] conterá o fatorial do valor inicial de [X]. *)

Definition fact_in_coq : com :=
  <{ Z := X;
     Y := 1;
     while Z <> 0 do
       Y := Y * Z;
       Z := Z - 1
     end }>.

Print fact_in_coq.

(* ================================================================= *)
(** ** Removendo o Açúcar das Notações *)

(** O Rocq oferece um conjunto rico de recursos para lidar com a
    complexidade crescente dos objetos com que trabalhamos, como coerções
    e notações. No entanto, seu uso intenso pode dificultar o
    entendimento do que as expressões que digitamos realmente significam.
    Nessas situações, muitas vezes é instrutivo "desligar" esses recursos
    para obter uma visão mais elementar das coisas, usando os seguintes
    comandos:

    - [Unset Printing Notations] (desfaça com [Set Printing Notations])
    - [Set Printing Coercions] (desfaça com [Unset Printing Coercions])
    - [Set Printing All] (desfaça com [Unset Printing All])

    Esses comandos também podem ser usados no meio de uma prova, para
    detalhar o objetivo e o contexto atuais. *)

Unset Printing Notations.
Print fact_in_coq.
(* ===>
   fact_in_coq =
   CSeq (CAsgn Z X)
        (CSeq (CAsgn Y (S O))
              (CWhile (BNot (BEq Z O))
                      (CSeq (CAsgn Y (AMult Y Z))
                            (CAsgn Z (AMinus Z (S O))))))
        : com *)
Set Printing Notations.

Print example_bexp.
(* ===> example_bexp = <{(true && ~ (X <= 4))}> *)

Set Printing Coercions.
Print example_bexp.
(* ===> example_bexp = <{(true && ~ (AId X <= ANum 4))}> *)

Print fact_in_coq.
(* ===>
  fact_in_coq =
  <{ Z := (AId X);
     Y := (ANum 1);
     while ~ (AId Z) = (ANum 0) do
       Y := (AId Y) * (AId Z);
       Z := (AId Z) - (ANum 1)
     end }>
       : com *)
Unset Printing Coercions.

(* ================================================================= *)
(** ** [Locate] Novamente *)

(* ----------------------------------------------------------------- *)
(** *** Encontrando identificadores *)

(** Quando usado com um identificador, [Locate] imprime o caminho
    completo de cada valor no escopo com o mesmo nome.  Isso é útil para
    resolver problemas causados por sombreamento de variáveis. *)
Locate aexp.
(* ===>
     Inductive LF.Imp.aexp
     Inductive LF.Imp.AExp.aexp
       (shorter name to refer to it in current context is AExp.aexp)
     Inductive LF.Imp.aevalR_division.aexp
       (shorter name to refer to it in current context is aevalR_division.aexp)
     Inductive LF.Imp.aevalR_extended.aexp
       (shorter name to refer to it in current context is aevalR_extended.aexp)
*)
(* ----------------------------------------------------------------- *)
(** *** Encontrando notações *)

(** Diante de uma notação desconhecida, você pode usar [Locate] com uma
    string contendo um de seus símbolos para ver suas possíveis
    interpretações. *)
Locate "&&".
(* ===>
    Notation
      "x && y" := BAnd x y (default interpretation)
      "x && y" := andb x y : bool_scope (default interpretation)
*)
Locate ";".
(* ===>
    Notation
      "x '|->' v ';' m" := (update m x v) (default interpretation)
      "x ; y" := (CSeq x y) (default interpretation)
      "x '!->' v ';' m" := (t_update m x v) (default interpretation)
      "[ x ; y ; .. ; z ]" := cons x (cons y .. (cons z nil) ..) : list_scope
      (default interpretation) *)

Locate "while".
(* ===>
    Notation
      "'while' x 'do' y 'end'" :=
          (CWhile x y) (default interpretation)
*)

(* ================================================================= *)
(** ** Mais Exemplos *)

(* ----------------------------------------------------------------- *)
(** *** Atribuição: *)

Definition plus2 : com :=
  <{ X := X + 2 }>.

Definition XtimesYinZ : com :=
  <{ Z := X * Y }>.

(* ----------------------------------------------------------------- *)
(** *** Laços *)

Definition subtract_slowly_body : com :=
  <{ Z := Z - 1 ;
     X := X - 1 }>.

Definition subtract_slowly : com :=
  <{ while X <> 0 do
       subtract_slowly_body
     end }>.

Definition subtract_3_from_5_slowly : com :=
  <{ X := 3 ;
     Z := 5 ;
     subtract_slowly }>.

(* ----------------------------------------------------------------- *)
(** *** Um laço infinito: *)

Definition loop : com :=
  <{ while true do
       skip
     end }>.


(* ################################################################# *)
(** * Avaliando Comandos *)

(** Em seguida, precisamos definir o que significa avaliar um comando
    Imp.  O fato de laços [while] não terminarem necessariamente torna a
    definição de uma função de avaliação complicada... *)

(* ================================================================= *)
(** ** Avaliação como Função (Tentativa Fracassada) *)

(** Aqui está uma tentativa de definir uma função de avaliação para
    comandos (com um caso [while] falso). *)

Fixpoint ceval_fun_no_while (st : state) (c : com) : state :=
  match c with
    | <{ skip }> =>
        st
    | <{ x := a }> =>
        (x !-> aeval st a ; st)
    | <{ c1 ; c2 }> =>
        let st' := ceval_fun_no_while st c1 in
        ceval_fun_no_while st' c2
    | <{ if b then c1 else c2 end}> =>
        if (beval st b)
          then ceval_fun_no_while st c1
          else ceval_fun_no_while st c2
    | <{ while b do c end }> =>
        st  (* falso *)
  end.

(** Em uma linguagem de programação funcional mais convencional, como
    OCaml ou Haskell, poderíamos adicionar o caso [while] assim:

        Fixpoint ceval_fun (st : state) (c : com) : state :=
          match c with
            ...
            | <{ while b do c end}> =>
                if (beval st b)
                  then ceval_fun st <{c ; while b do c end}>
                  else st
          end.

    O Rocq não aceita tal definição ("Error: Cannot guess decreasing
    argument of fix") porque a função que queremos definir não tem
    término garantido. De fato, ela _não_ termina sempre: por exemplo, a
    versão completa da função [ceval_fun] aplicada ao programa [loop]
    acima nunca terminaria. Como o Rocq pretende ser não apenas uma
    linguagem de programação funcional, mas também uma lógica
    consistente, qualquer função que potencialmente não termine precisa
    ser rejeitada.

    Aqui está um exemplo que mostra o que daria errado se o Rocq
    permitisse funções recursivas que não terminam:

         Fixpoint loop_false (n : nat) : False := loop_false n.

    Ou seja, proposições como [False] se tornariam demonstráveis
    ([loop_false 0] seria uma prova de [False]), o que seria um desastre
    para a consistência lógica do Rocq.

    Assim, como não termina para todas as entradas, [ceval_fun] não pode
    ser escrita em Rocq -- pelo menos não sem truques e contornos
    adicionais (veja o capítulo [ImpCEvalFun] se tiver curiosidade sobre
    eles). *)

(* ================================================================= *)
(** ** Avaliação como Relação *)

(** Aqui está uma forma melhor: definir [ceval] como uma _relação_ em
    vez de uma _função_ -- isto é, fazer seu resultado ser uma [Prop] em
    vez de um [state], parecido com o que fizemos para [aevalR]
    acima. *)

(** Essa é uma mudança importante.  Além de nos livrar de contornos
    desajeitados, ela nos dá muito mais flexibilidade na definição.  Por
    exemplo, se adicionarmos à linguagem recursos não determinísticos
    como [any], queremos que a definição de avaliação seja não
    determinística -- isto é, além de não ser total, ela nem sequer será
    uma função! *)

(** Usaremos a notação [st =[ c ]=> st'] para a relação [ceval]:
    [st =[ c ]=> st'] significa que executar o programa [c] em um estado
    inicial [st] resulta em um estado final [st'].  Isso pode ser lido
    como "[c] leva o estado [st] a [st']". *)

(* ----------------------------------------------------------------- *)
(** *** Semântica Operacional *)

(** Aqui está uma definição informal da avaliação, apresentada como
    regras de inferência para facilitar a leitura:

                           -----------------                            (E_Skip)
                           st =[ skip ]=> st

                           aeval st a = n
                   -------------------------------                      (E_Asgn)
                   st =[ x := a ]=> (x !-> n ; st)

                           st  =[ c1 ]=> st'
                           st' =[ c2 ]=> st''
                         ---------------------                           (E_Seq)
                         st =[ c1;c2 ]=> st''

                          beval st b = true
                           st =[ c1 ]=> st'
                --------------------------------------               (E_IfTrue)
                st =[ if b then c1 else c2 end ]=> st'

                         beval st b = false
                           st =[ c2 ]=> st'
                --------------------------------------              (E_IfFalse)
                st =[ if b then c1 else c2 end ]=> st'

                         beval st b = false
                    -----------------------------                 (E_WhileFalse)
                    st =[ while b do c end ]=> st

                          beval st b = true
                           st =[ c ]=> st'
                  st' =[ while b do c end ]=> st''
                  --------------------------------                 (E_WhileTrue)
                  st  =[ while b do c end ]=> st''
*)

(** Aqui está a definição formal.  Certifique-se de entender como ela
    corresponde às regras de inferência. *)

Reserved Notation
         "st0 '=[' c ']=>' st1"
         (at level 40, c custom com at level 99,
          st0 constr, st1 constr at next level,
          format "'[hv' st0  =[ '/  ' '[' c ']' '/' ]=>  st1 ']'").

Inductive ceval : com -> state -> state -> Prop :=
  | E_Skip : forall st,
      st =[ skip ]=> st
  | E_Asgn  : forall st a n x,
      aeval st a = n ->
      st =[ x := a ]=> (x !-> n ; st)
  | E_Seq : forall c1 c2 st st' st'',
      st  =[ c1 ]=> st'  ->
      st' =[ c2 ]=> st'' ->
      st  =[ c1 ; c2 ]=> st''
  | E_IfTrue : forall st st' b c1 c2,
      beval st b = true ->
      st =[ c1 ]=> st' ->
      st =[ if b then c1 else c2 end]=> st'
  | E_IfFalse : forall st st' b c1 c2,
      beval st b = false ->
      st =[ c2 ]=> st' ->
      st =[ if b then c1 else c2 end]=> st'
  | E_WhileFalse : forall b st c,
      beval st b = false ->
      st =[ while b do c end ]=> st
  | E_WhileTrue : forall st st' st'' b c,
      beval st b = true ->
      st  =[ c ]=> st' ->
      st' =[ while b do c end ]=> st'' ->
      st  =[ while b do c end ]=> st''

  where "st0 =[ c ]=> st1" := (ceval c st0 st1).

(** O custo de definir a avaliação como uma relação em vez de uma função
    é que agora precisamos construir uma _prova_ de que um programa é
    avaliado para um certo estado resultante, em vez de simplesmente
    deixar o mecanismo de computação do Rocq fazer isso por nós. *)

Example ceval_example1:
  empty_st =[
     X := 2;
     if (X <= 1)
       then Y := 3
       else Z := 4
     end
  ]=> (Z !-> 4 ; X !-> 2).
Proof.
  (* Precisamos fornecer o estado intermediário *)
  apply E_Seq with (X !-> 2).
  - (* comando de atribuição *)
    apply E_Asgn. reflexivity.
  - (* comando if *)
    apply E_IfFalse.
    + reflexivity.
    + apply E_Asgn. reflexivity.
Qed.

(** **** Exercício: 2 estrelas, padrão (ceval_example2) *)
Example ceval_example2:
  empty_st =[
    X := 0;
    Y := 1;
    Z := 2
  ]=> (Z !-> 2 ; Y !-> 1 ; X !-> 0).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

Set Printing Implicit.
Check @ceval_example2.

(** **** Exercício: 3 estrelas, padrão, opcional (pup_to_n)

    Escreva um programa Imp que some os números de [1] até [X]
    (inclusive: [1 + 2 + ... + X]) na variável [Y].  Seu programa deve
    atualizar o estado como mostrado no teorema [pup_to_2_ceval], do qual
    você pode fazer engenharia reversa para descobrir o programa que deve
    escrever.  A prova desse teorema será um tanto longa. *)

Definition pup_to_n : com
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

Theorem pup_to_2_ceval :
  (X !-> 2) =[
    pup_to_n
  ]=> (X !-> 0 ; Y !-> 3 ; X !-> 1 ; Y !-> 2 ; Y !-> 0 ; X !-> 2).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(* ================================================================= *)
(** ** Determinismo da Avaliação *)

(** Mudar de uma definição computacional para uma definição relacional da
    avaliação é uma boa decisão, porque nos livra da exigência artificial
    de que a avaliação seja uma função total.  Mas isso também levanta
    uma questão: a segunda definição de avaliação é realmente uma
    _função_ parcial?  Ou é possível que, partindo do mesmo estado [st],
    pudéssemos avaliar um comando [c] de formas diferentes e chegar a
    dois estados de saída diferentes, [st1] e [st2]?

    Na verdade, isso não pode acontecer: [ceval] _é_ uma função
    parcial: *)

Theorem ceval_deterministic: forall c st st1 st2,
     st =[ c ]=> st1  ->
     st =[ c ]=> st2 ->
     st1 = st2.
Proof.
  intros c st st1 st2 E1 E2.
  generalize dependent st2.
  induction E1; intros st2 E2; inversion E2; subst.
  - (* E_Skip *) reflexivity.
  - (* E_Asgn *) reflexivity.
  - (* E_Seq *)
    rewrite (IHE1_1 st'0 H1) in *.
    apply IHE1_2. assumption.
  - (* E_IfTrue, b é avaliado como true *)
      apply IHE1. assumption.
  - (* E_IfTrue,  b é avaliado como false (contradição) *)
      rewrite H in H5. discriminate.
  - (* E_IfFalse, b é avaliado como true (contradição) *)
      rewrite H in H5. discriminate.
  - (* E_IfFalse, b é avaliado como false *)
      apply IHE1. assumption.
  - (* E_WhileFalse, b é avaliado como false *)
    reflexivity.
  - (* E_WhileFalse, b é avaliado como true (contradição) *)
    rewrite H in H2. discriminate.
  - (* E_WhileTrue, b é avaliado como false (contradição) *)
    rewrite H in H4. discriminate.
  - (* E_WhileTrue, b é avaliado como true *)
    rewrite (IHE1_1 st'0 H3) in *.
    apply IHE1_2. assumption.  Qed.

(* ################################################################# *)
(** * Raciocinando sobre Programas Imp *)

(** Veremos técnicas mais sistemáticas e poderosas para raciocinar sobre
    programas Imp em _Programming Language Foundations_, mas já podemos
    fazer algumas coisas (ainda que de forma um tanto baixo nível) apenas
    trabalhando com as definições puras.  Esta seção explora alguns
    exemplos. *)

Theorem plus2_spec : forall st n st',
  st X = n ->
  st =[ plus2 ]=> st' ->
  st' X = n + 2.
Proof.
  intros st n st' HX Heval.

  (** Inverter [Heval] essencialmente força o Rocq a expandir um passo da
      computação de [ceval] -- neste caso, revelando que [st'] deve ser
      [st] estendido com o novo valor de [X], já que [plus2] é uma
      atribuição. *)

  inversion Heval. subst. clear Heval. simpl.
  apply t_update_eq.  Qed.

(** **** Exercício: 3 estrelas, padrão, opcional (XtimesYinZ_spec)

    Enuncie e prove uma especificação de [XtimesYinZ]. *)

(* FILL IN HERE *)

(* Do not modify the following line: *)
Definition manual_grade_for_XtimesYinZ_spec : option (nat*string) := None.
(** [] *)

(** **** Exercício: 3 estrelas, padrão, especialmente útil (loop_never_stops) *)
Theorem loop_never_stops : forall st st',
  ~(st =[ loop ]=> st').
Proof.
  intros st st' contra. unfold loop in contra.
  remember <{ while true do skip end }> as loopdef
           eqn:Heqloopdef.

  (** Prossiga por indução na derivação suposta que mostra que [loopdef]
      termina.  A maioria dos casos é imediatamente contraditória e,
      portanto, pode ser resolvida em um passo com [discriminate]. *)

  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercício: 3 estrelas, padrão (no_whiles_eqv)

    Considere a seguinte função: *)

Fixpoint no_whiles (c : com) : bool :=
  match c with
  | <{ skip }> =>
      true
  | <{ _ := _ }> =>
      true
  | <{ c1 ; c2 }> =>
      andb (no_whiles c1) (no_whiles c2)
  | <{ if _ then ct else cf end }> =>
      andb (no_whiles ct) (no_whiles cf)
  | <{ while _ do _ end }>  =>
      false
  end.

(** Este predicado produz [true] apenas em programas que não têm laços
    while.  Usando [Inductive], escreva uma propriedade [no_whilesR] tal
    que [no_whilesR c] seja demonstrável exatamente quando [c] for um
    programa sem laços while.  Depois prove sua equivalência com
    [no_whiles]. *)

Inductive no_whilesR: com -> Prop :=
 (* FILL IN HERE *)
.

Theorem no_whiles_eqv:
  forall c, no_whiles c = true <-> no_whilesR c.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercício: 4 estrelas, padrão (no_whiles_terminating)

    Programas Imp que não envolvem laços while sempre terminam.  Enuncie
    e prove um teorema [no_whiles_terminating] que diga isso.

    Use [no_whiles] ou [no_whilesR], como preferir. *)

(* FILL IN HERE *)

(* Do not modify the following line: *)
Definition manual_grade_for_no_whiles_terminating : option (nat*string) := None.
(** [] *)

(* ################################################################# *)
(** * Exercícios Adicionais *)

(** **** Exercício: 3 estrelas, padrão (stack_compiler)

    Calculadoras HP antigas, linguagens de programação como Forth e
    Postscript e máquinas abstratas como a Máquina Virtual Java avaliam
    expressões aritméticas usando uma _pilha_. Por exemplo, a expressão

      (2*3)+(3*(4-2))

   seria escrita como

      2 3 * 3 4 2 - * +

   e avaliada assim (onde mostramos o programa sendo avaliado à direita
   e o conteúdo da pilha à esquerda):

      [ ]           |    2 3 * 3 4 2 - * +
      [2]           |    3 * 3 4 2 - * +
      [3, 2]        |    * 3 4 2 - * +
      [6]           |    3 4 2 - * +
      [3, 6]        |    4 2 - * +
      [4, 3, 6]     |    2 - * +
      [2, 4, 3, 6]  |    - * +
      [2, 3, 6]     |    * +
      [6, 6]        |    +
      [12]          |

  O objetivo deste exercício é escrever um pequeno compilador que
  traduza [aexp]s em instruções de uma máquina de pilha.

  O conjunto de instruções da nossa linguagem de pilha consistirá nas
  seguintes instruções:
     - [SPush n]: Empilha o número [n].
     - [SLoad x]: Carrega o identificador [x] da memória e o empilha
     - [SPlus]:   Desempilha os dois números do topo, soma-os e empilha
                  o resultado.
     - [SMinus]:  Semelhante, mas subtrai o primeiro número do segundo.
     - [SMult]:   Semelhante, mas multiplica. *)

Inductive sinstr : Type :=
| SPush (n : nat)
| SLoad (x : string)
| SPlus
| SMinus
| SMult.

(** Escreva uma função que avalie programas na linguagem de pilha. Ela
    deve receber como entrada um estado, uma pilha representada como uma
    lista de números (o item do topo é a cabeça da lista) e um programa
    representado como uma lista de instruções, e deve retornar a pilha
    após a execução do programa.  Teste sua função nos exemplos abaixo.

    Note que não está especificado o que fazer ao encontrar uma instrução
    [SPlus], [SMinus] ou [SMult] se a pilha contiver menos de dois
    elementos.  Em certo sentido, não importa o que façamos, já que um
    compilador correto nunca emitirá um programa malformado assim.  Mas,
    pensando nos exercícios posteriores, é melhor pular a instrução
    problemática e continuar com a próxima.  *)

Fixpoint s_execute (st : state) (stack : list nat)
                   (prog : list sinstr)
                 : list nat
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

Check s_execute.

Example s_execute1 :
     s_execute empty_st []
       [SPush 5; SPush 3; SPush 1; SMinus]
   = [2; 5].
(* FILL IN HERE *) Admitted.

Example s_execute2 :
     s_execute (X !-> 3) [3;4]
       [SPush 4; SLoad X; SMult; SPlus]
   = [15; 4].
(* FILL IN HERE *) Admitted.

(** Em seguida, escreva uma função que compile uma [aexp] em um programa
    de máquina de pilha. O efeito de executar o programa deve ser o mesmo
    que empilhar o valor da expressão. *)

Fixpoint s_compile (e : aexp) : list sinstr
  (* REPLACE THIS LINE WITH ":= _your_definition_ ." *). Admitted.

(** Depois de definir [s_compile], prove o seguinte para testar se ela
    funciona. *)

Example s_compile1 :
  s_compile <{ X - (2 * Y) }>
  = [SLoad X; SPush 2; SLoad Y; SMult; SMinus].
(* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercício: 3 estrelas, padrão (execute_app) *)

(** A execução pode ser decomposta no seguinte sentido: executar o
    programa de pilha [p1 ++ p2] é o mesmo que executar [p1], pegar a
    pilha resultante e executar [p2] a partir dela. Prove esse fato. *)

Theorem execute_app : forall st p1 p2 stack,
  s_execute st stack (p1 ++ p2) = s_execute st (s_execute st stack p1) p2.
Proof.
  (* FILL IN HERE *) Admitted.

(** [] *)

(** **** Exercício: 3 estrelas, padrão (stack_compiler_correct) *)

(** Agora vamos provar a correção do compilador implementado no exercício
    anterior.  Comece provando o lema a seguir. Se ficar difícil,
    considere se sua implementação de [s_execute] ou [s_compile] poderia
    ser simplificada. *)

Lemma s_compile_correct_aux : forall st e stack,
  s_execute st stack (s_compile e) = aeval st e :: stack.
Proof.
  (* FILL IN HERE *) Admitted.

(** O teorema principal deve ser um corolário muito fácil desse lema. *)

Theorem s_compile_correct : forall (st : state) (e : aexp),
  s_execute st [] (s_compile e) = [ aeval st e ].
Proof.
  (* FILL IN HERE *) Admitted.

(** [] *)

(** **** Exercício: 3 estrelas, padrão, opcional (short_circuit)

    A maioria das linguagens de programação modernas usa uma regra de
    avaliação em "curto-circuito" para o [and] booleano: para avaliar
    [BAnd b1 b2], primeiro avalie [b1].  Se o resultado for [false],
    então toda a expressão [BAnd] é avaliada como [false] imediatamente,
    sem avaliar [b2].  Caso contrário, [b2] é avaliada para determinar o
    resultado da expressão [BAnd].

    Escreva uma versão alternativa de [beval] que faça a avaliação em
    curto-circuito de [BAnd] dessa maneira e prove que ela é equivalente
    a [beval].  (N.B. Isso só é verdade porque a avaliação de expressões
    em Imp é bem simples.  Em uma linguagem maior, na qual avaliar uma
    expressão pudesse divergir, o [BAnd] em curto-circuito _não_ seria
    equivalente ao original, pois faria mais programas terminarem.) *)

(* FILL IN HERE

    [] *)

Module BreakImp.
(** **** Exercício: 4 estrelas, padrão, opcional (break_imp)

    Linguagens imperativas como C e Java geralmente incluem uma instrução
    [break] ou semelhante para interromper a execução de laços. Neste
    exercício, consideramos como adicionar [break] a Imp.  Primeiro,
    precisamos enriquecer a linguagem de comandos com um caso
    adicional. *)

Inductive com : Type :=
  | CSkip
  | CBreak                        (* <--- NOVO *)
  | CAsgn (x : string) (a : aexp)
  | CSeq (c1 c2 : com)
  | CIf (b : bexp) (c1 c2 : com)
  | CWhile (b : bexp) (c : com).

Notation "'break'" := CBreak (in custom com at level 0) : com_scope.
Notation "'skip'"  := CSkip
  (in custom com at level 0) : com_scope.
Notation "x := y"  := (CAsgn x y)
  (in custom com at level 0, x constr at level 0, y at level 85, no associativity,
    format "x  :=  y") : com_scope.
Notation "x ; y" := (CSeq x y)
  (in custom com at level 90,
    right associativity,
    format "'[v' x ; '/' y ']'") : com_scope.
Notation "'if' x 'then' y 'else' z 'end'" := (CIf x y z)
  (in custom com at level 89, x at level 99, y at level 99, z at level 99,
    format "'[v' 'if'  x  'then' '/  ' y '/' 'else' '/  ' z '/' 'end' ']'") : com_scope.
Notation "'while' x 'do' y 'end'" := (CWhile x y)
  (in custom com at level 89, x at level 99, y at level 99,
    format "'[v' 'while'  x  'do' '/  ' y '/' 'end' ']'") : com_scope.

(** Em seguida, precisamos definir o comportamento de [break].
    Informalmente, sempre que [break] é executado em uma sequência de
    comandos, ele interrompe a execução dessa sequência e sinaliza que o
    laço envolvente mais interno deve terminar.  (Se não houver nenhum
    laço envolvente, o programa inteiro simplesmente termina.)  O estado
    final deve ser o mesmo em que a instrução [break] foi executada.

    Um ponto importante é o que fazer quando há vários laços envolvendo
    um dado [break]. Nesses casos, [break] deve terminar apenas o laço
    _mais interno_. Assim, depois de executar o seguinte...

       X := 0;
       Y := 1;
       while 0 <> Y do
         while true do
           break
         end;
         X := 1;
         Y := Y - 1
       end

    ... o valor de [X] deve ser [1], e não [0].

    Uma forma de expressar esse comportamento é adicionar à relação de
    avaliação outro parâmetro que especifique se a avaliação de um
    comando executa uma instrução [break]: *)

Inductive result : Type :=
  | SContinue
  | SBreak.

Reserved Notation
         "st0 '=[' c ']=>' st1 '/' s"
         (at level 40, c custom com at level 99,
          st0 constr, st1 constr at next level,
          format "'[hv' st0  =[ '/  ' '[' c ']' '/' ]=>  st1 / s ']'").

(** Intuitivamente, [st =[ c ]=> st' / s] significa que, se [c] for
    iniciado no estado [st], então ele termina no estado [st'] e ou
    sinaliza que o laço envolvente mais interno (ou o programa inteiro)
    deve sair imediatamente ([s = SBreak]), ou que a execução deve
    continuar normalmente ([s = SContinue]).

    A definição da relação "[st =[ c ]=> st' / s]" é muito parecida com a
    que demos acima para a relação de avaliação comum
    ([st =[ c ]=> st']) -- só precisamos tratar os sinais de término
    adequadamente:

    - Se o comando é [skip], o estado não muda e a execução de qualquer
      laço envolvente pode continuar normalmente.

    - Se o comando é [break], o estado permanece inalterado, mas
      sinalizamos um [SBreak].

    - Se o comando é uma atribuição, atualizamos a associação daquela
      variável no estado de acordo e sinalizamos que a execução pode
      continuar normalmente.

    - Se o comando é da forma [if b then c1 else c2 end], o estado é
      atualizado como na semântica original de Imp, exceto que também
      propagamos o sinal da execução do ramo que foi tomado.

    - Se o comando é uma sequência [c1 ; c2], primeiro executamos [c1].
      Se isso produzir um [SBreak], pulamos a execução de [c2] e
      propagamos o sinal [SBreak] para o contexto envolvente; o estado
      resultante é o mesmo obtido ao executar apenas [c1]. Caso
      contrário, executamos [c2] no estado obtido após executar [c1] e
      propagamos o sinal gerado ali.

    - Por fim, para um laço da forma [while b do c end], a semântica é
      quase a mesma de antes. A única diferença é que, quando [b] é
      avaliado como verdadeiro, executamos [c] e verificamos o sinal que
      ele levanta.  Se o sinal for [SContinue], a execução prossegue como
      na semântica original. Caso contrário, interrompemos a execução do
      laço, e o estado resultante é o mesmo que resulta da execução da
      iteração atual.  Em ambos os casos, como [break] só termina o laço
      mais interno, [while] sinaliza [SContinue]. *)

(** Com base na descrição acima, complete a definição da relação
    [ceval]. *)

Inductive ceval : com -> state -> result -> state -> Prop :=
  | E_Skip : forall st,
      st =[ CSkip ]=> st / SContinue
  (* FILL IN HERE *)

  where "st '=[' c ']=>' st' '/' s" := (ceval c st s st').

(** Agora prove as seguintes propriedades da sua definição de
    [ceval]: *)

Theorem break_ignore : forall c st st' s,
     st =[ break; c ]=> st' / s ->
     st = st'.
Proof.
  (* FILL IN HERE *) Admitted.

Theorem while_continue : forall b c st st' s,
  st =[ while b do c end ]=> st' / s ->
  s = SContinue.
Proof.
  (* FILL IN HERE *) Admitted.

Theorem while_stops_on_break : forall b c st st',
  beval st b = true ->
  st =[ c ]=> st' / SBreak ->
  st =[ while b do c end ]=> st' / SContinue.
Proof.
  (* FILL IN HERE *) Admitted.

Theorem seq_continue : forall c1 c2 st st' st'',
  st =[ c1 ]=> st' / SContinue ->
  st' =[ c2 ]=> st'' / SContinue ->
  st =[ c1 ; c2 ]=> st'' / SContinue.
Proof.
  (* FILL IN HERE *) Admitted.

Theorem seq_stops_on_break : forall c1 c2 st st',
  st =[ c1 ]=> st' / SBreak ->
  st =[ c1 ; c2 ]=> st' / SBreak.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercício: 3 estrelas, avançado, opcional (while_break_true) *)
Theorem while_break_true : forall b c st st',
  st =[ while b do c end ]=> st' / SContinue ->
  beval st' b = true ->
  exists st'', st'' =[ c ]=> st' / SBreak.
Proof.
(* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercício: 4 estrelas, avançado, opcional (ceval_deterministic) *)
Theorem ceval_deterministic: forall (c:com) st st1 st2 s1 s2,
     st =[ c ]=> st1 / s1 ->
     st =[ c ]=> st2 / s2 ->
     st1 = st2 /\ s1 = s2.
Proof.
  (* FILL IN HERE *) Admitted.

(** [] *)
End BreakImp.

(** **** Exercício: 4 estrelas, padrão, opcional (add_for_loop)

    Adicione laços [for] no estilo de C à linguagem de comandos, atualize
    a definição de [ceval] para definir a semântica dos laços [for] e
    adicione casos para laços [for] conforme necessário, de modo que
    todas as provas deste arquivo sejam aceitas pelo Rocq.

    Um laço [for] deve ser parametrizado por (a) uma instrução executada
    inicialmente, (b) um teste executado a cada iteração do laço para
    determinar se ele deve continuar, (c) uma instrução executada ao
    final de cada iteração e (d) uma instrução que forma o corpo do laço.
    (Você não precisa se preocupar em criar uma Notation concreta para
    laços [for], mas fique à vontade para brincar com isso também, se
    quiser.) *)

(* FILL IN HERE

    [] *)

(* 2026-08-24 10:06 *)
