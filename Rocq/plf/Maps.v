(** * Maps: Mapas Totais e Parciais *)

(** _Mapas_ (ou _dicionários_) são estruturas de dados onipresentes tanto
    na programação comum quanto na teoria de linguagens de programação;
    vamos precisar deles em muitos pontos dos próximos capítulos.

    Eles também são um bom estudo de caso usando ideias que vimos em
    capítulos anteriores, incluindo a construção de estruturas de dados a
    partir de funções de ordem superior (de [Basics] e [Poly]) e o uso de
    reflexão para simplificar provas (de [IndProp]).

    Vamos definir dois tipos de mapas: mapas _totais_, que incluem um
    elemento ''padrão'' a ser retornado quando a chave consultada não
    existe, e mapas _parciais_, que em vez disso retornam um [option]
    para indicar sucesso ou falha.  Mapas parciais são definidos em
    termos de mapas totais, usando [None] como elemento padrão. *)

(* ################################################################# *)
(** * A Biblioteca Padrão *)

(** Uma pequena digressão antes de começarmos...

    Diferentemente dos capítulos que vimos até agora, este não faz
    [Require Import] do capítulo anterior (nem, transitivamente, de todos
    os capítulos anteriores).  Em vez disso, neste capítulo e daqui em
    diante, vamos importar as definições e teoremas de que precisamos
    diretamente da biblioteca padrão do Rocq.  Você não deve notar muita
    diferença, porém, porque tomamos o cuidado de nomear nossas próprias
    definições e teoremas da mesma forma que seus equivalentes na
    biblioteca padrão, sempre que há sobreposição. *)

From Stdlib Require Import Arith.
From Stdlib Require Import Bool.
From Stdlib Require Export Strings.String.
From Stdlib Require Import FunctionalExtensionality.
From Stdlib Require Import List.
Import ListNotations.

(** A documentação da biblioteca padrão pode ser encontrada em
    https://rocq-prover.org/doc/V9.0.0/stdlib/index.html.

    O comando [Search] é uma boa forma de procurar teoremas que envolvem
    objetos de tipos específicos. Veja [Lists] para relembrar como
    usá-lo. *)

(** Se quiser descobrir como ou onde uma notação é definida, o comando
    [Locate] é útil.  Por exemplo, onde a operação de adição de naturais
    é definida na biblioteca padrão? *)

Locate "+".

(** (Há vários usos da notação [+], mas apenas um para naturais.) *)

Print Init.Nat.add.

(** Veremos mais alguns usos de [Locate] no capítulo [Imp]. *)

(* ################################################################# *)
(** * Identificadores *)

(** Para definir mapas, primeiro precisamos de um tipo para as chaves que
    usaremos para indexá-los.  Em [Lists.v] introduzimos um tipo novo
    [id] com um propósito semelhante; aqui e no restante de _Software
    Foundations_ usaremos o tipo [string] da biblioteca padrão do
    Rocq. *)

(** Para comparar strings, usamos a função [eqb_refl] do módulo [String]
    da biblioteca padrão. *)

Check String.eqb_refl :
  forall x : string, (x =? x)%string = true.

(** Usaremos com frequência algumas propriedades básicas da igualdade de
    strings... *)
Check String.eqb_eq :
  forall n m : string, (n =? m)%string = true <-> n = m.
Check String.eqb_neq :
  forall n m : string, (n =? m)%string = false <-> n <> m.
Check String.eqb_spec :
  forall x y : string, reflect (x = y) (String.eqb x y).

(* ################################################################# *)
(** * Mapas Totais *)

(** Nossa principal tarefa neste capítulo será construir uma definição de
    mapas parciais com comportamento semelhante à que vimos no capítulo
    [Lists], além dos lemas que descrevem esse comportamento.

    Desta vez, porém, vamos usar _funções_, em vez de listas de pares
    chave-valor, para construir mapas.  A vantagem dessa representação é
    que ela oferece uma visão mais ''extensional'' dos mapas: dois mapas
    que respondem às consultas da mesma forma serão representados
    exatamente pela mesma função, e não apenas por estruturas de lista
    ''equivalentes''.  Isso simplifica provas que usam mapas. *)

(** Chegamos aos mapas parciais em dois passos.  Primeiro, definimos um
    tipo de _mapas totais_ que retornam um valor padrão quando buscamos
    uma chave que não está presente no mapa. *)

Definition total_map (A : Type) := string -> A.

(** Intuitivamente, um mapa total sobre um tipo de elemento [A] é apenas
    uma função que pode ser usada para buscar [string]s, produzindo
    [A]s. *)

(** A função [t_empty] produz um mapa total vazio, dado um elemento
    padrão; esse mapa sempre retorna o elemento padrão quando aplicado a
    qualquer string. *)

Definition t_empty {A : Type} (v : A) : total_map A :=
  (fun _ => v).

(** Mais interessante é a função de atualização de mapas, que (como
    sempre) recebe um mapa [m], uma chave [x] e um valor [v] e retorna um
    novo mapa que leva [x] a [v] e leva qualquer outra chave para onde
    [m] levaria.  A novidade aqui é que obtemos esse efeito envolvendo a
    função antiga em uma nova função. *)

Definition t_update {A : Type} (m : total_map A)
                    (x : string) (v : A) :=
  fun x' => if String.eqb x x' then v else m x'.

(** Esta definição é um bom exemplo de programação de ordem superior:
    [t_update] recebe uma _função_ [m] e produz uma nova função
    [fun x' => ...] que se comporta como o mapa desejado. *)

(** Por exemplo, podemos construir um mapa de [string]s para [bool]s, em
    que [''foo''] e [''bar''] são mapeadas para [true] e todas as outras
    chaves são mapeadas para [false], assim: *)

Definition examplemap :=
  t_update (t_update (t_empty false) "foo" true)
           "bar" true.

(** Em seguida, vamos introduzir algumas notações para facilitar o
    trabalho com mapas. *)

(** Primeiro, usamos a seguinte notação para representar um mapa total
    vazio com um valor padrão. *)
Notation "'__' '!->' v" := (t_empty v)
  (at level 100, right associativity).

Example example_empty := ( false).

(** Depois, introduzimos uma notação simbólica para estender um mapa
    existente com uma nova associação. *)
Notation "x '!->' v ';' m" := (t_update m x v)
                                (at level 100, v constr at level 100, right associativity).

(** O [examplemap] acima agora pode ser definido da seguinte forma: *)

Definition examplemap' :=
  ( "bar" !-> true;
    "foo" !-> true;
    __    !-> false
  ).

(** Isso completa a definição de mapas totais.  Note que não precisamos
    definir uma operação [find] nessa representação de mapas, pois ela é
    simplesmente a aplicação de função! *)

Example update_example1 : examplemap' "baz" = false.
Proof. reflexivity. Qed.

Example update_example2 : examplemap' "foo" = true.
Proof. reflexivity. Qed.

Example update_example3 : examplemap' "quux" = false.
Proof. reflexivity. Qed.

Example update_example4 : examplemap' "bar" = true.
Proof. reflexivity. Qed.

(** Quando usarmos mapas em capítulos posteriores, precisaremos de vários
    fatos fundamentais sobre como eles se comportam. *)

(** Mesmo que você não faça os exercícios a seguir, certifique-se de
    entender completamente os enunciados dos lemas! *)

(** (Algumas das provas exigem o axioma da extensionalidade funcional,
    que foi discutido no capítulo [Logic].) *)

(** **** Exercício: 1 estrela, padrão, opcional (t_apply_empty)

    Primeiro, o mapa vazio retorna seu elemento padrão para todas as
    chaves: *)

Lemma t_apply_empty : forall (A : Type) (x : string) (v : A),
  (__ !-> v) x = v.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercício: 2 estrelas, padrão, opcional (t_update_eq)

    Em seguida, se atualizarmos um mapa [m] em uma chave [x] com um novo
    valor [v] e depois buscarmos [x] no mapa resultante do [update],
    receberemos [v] de volta: *)

Lemma t_update_eq : forall (A : Type) (m : total_map A) x v,
  (x !-> v ; m) x = v.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercício: 2 estrelas, padrão, opcional (t_update_neq)

    Por outro lado, se atualizarmos um mapa [m] em uma chave [x1] e
    depois buscarmos uma chave _diferente_ [x2] no mapa resultante,
    obteremos o mesmo resultado que [m] teria dado: *)

Theorem t_update_neq : forall (A : Type) (m : total_map A) x1 x2 v,
  x1 <> x2 ->
  (x1 !-> v ; m) x2 = m x2.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercício: 2 estrelas, padrão, opcional (t_update_shadow)

    Se atualizarmos um mapa [m] em uma chave [x] com um valor [v1] e
    depois atualizarmos novamente com a mesma chave [x] e outro valor
    [v2], o mapa resultante se comporta da mesma forma (dá o mesmo
    resultado quando aplicado a qualquer chave) que o mapa mais simples
    obtido fazendo apenas o segundo [update] em [m]: *)

Lemma t_update_shadow : forall (A : Type) (m : total_map A) x v1 v2,
  (x !-> v2 ; x !-> v1 ; m) = (x !-> v2 ; m).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercício: 2 estrelas, padrão (t_update_same)

    Dadas as [string]s [x1] e [x2], podemos usar a tática
    [destruct (eqb_spec x1 x2)] para fazer simultaneamente a análise de
    casos sobre o resultado de [String.eqb x1 x2] e gerar hipóteses sobre
    a igualdade (no sentido de [=]) de [x1] e [x2].  Usando o exemplo do
    capítulo [IndProp] como modelo, use [String.eqb_spec] para provar o
    teorema a seguir, que afirma que, se atualizarmos um mapa para
    atribuir à chave [x] o mesmo valor que ela já tem em [m], o resultado
    é igual a [m]: *)

Theorem t_update_same : forall (A : Type) (m : total_map A) x,
  (x !-> m x ; m) = m.
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(** **** Exercício: 3 estrelas, padrão, especialmente útil (t_update_permute)

    Da mesma forma, use [String.eqb_spec] para provar uma última
    propriedade da função [update]: se atualizarmos um mapa [m] em duas
    chaves distintas, a ordem das atualizações não importa. *)

Theorem t_update_permute : forall (A : Type) (m : total_map A)
                                  v1 v2 x1 x2,
  x2 <> x1 ->
  (x1 !-> v1 ; x2 !-> v2 ; m)
  =
  (x2 !-> v2 ; x1 !-> v1 ; m).
Proof.
  (* FILL IN HERE *) Admitted.
(** [] *)

(* ################################################################# *)
(** * Mapas parciais *)

(** Por fim, definimos _mapas parciais_ sobre os mapas totais.  Um mapa
    parcial com elementos do tipo [A] é simplesmente um mapa total com
    elementos do tipo [option A] e elemento padrão [None]. *)

Definition partial_map (A : Type) := total_map (option A).

Definition empty {A : Type} : partial_map A :=
  t_empty None.

Definition update {A : Type} (m : partial_map A)
           (x : string) (v : A) :=
  (x !-> Some v ; m).
(** Introduzimos uma notação semelhante para mapas parciais: *)
Notation "x '|->' v ';' m" := (update m x v)
  (at level 0, x constr, v at level 200, right associativity).

(** Também podemos ocultar o último caso quando ele é vazio. *)
Notation "x '|->' v" := (update empty x v)
  (at level 0, x constr, v at level 200).

Definition examplepmap :=
  ("Church" |-> true ; "Turing" |-> false).

(** Agora estendemos diretamente todos os lemas básicos sobre mapas
    totais para mapas parciais.  *)

Lemma apply_empty : forall (A : Type) (x : string),
  @empty A x = None.
Proof.
  intros. unfold empty. rewrite t_apply_empty.
  reflexivity.
Qed.

Lemma update_eq : forall (A : Type) (m : partial_map A) x v,
  (x |-> v ; m) x = Some v.
Proof.
  intros. unfold update. rewrite t_update_eq.
  reflexivity.
Qed.

(** O lema [update_eq] é usado com muita frequência em provas.
    Adicioná-lo ao "banco de dicas" (hint database) global do Rocq
    permite que táticas de automação de provas, como [auto], o
    encontrem. *)
#[global] Hint Resolve update_eq : core.

Theorem update_neq : forall (A : Type) (m : partial_map A) x1 x2 v,
  x2 <> x1 ->
  (x2 |-> v ; m) x1 = m x1.
Proof.
  intros A m x1 x2 v H.
  unfold update. rewrite t_update_neq.
  - reflexivity.
  - apply H.
Qed.

Lemma update_shadow : forall (A : Type) (m : partial_map A) x v1 v2,
  (x |-> v2 ; x |-> v1 ; m) = (x |-> v2 ; m).
Proof.
  intros A m x v1 v2. unfold update. rewrite t_update_shadow.
  reflexivity.
Qed.

Theorem update_same : forall (A : Type) (m : partial_map A) x v,
  m x = Some v ->
  (x |-> v ; m) = m.
Proof.
  intros A m x v H. unfold update. rewrite <- H.
  apply t_update_same.
Qed.

Theorem update_permute : forall (A : Type) (m : partial_map A)
                                x1 x2 v1 v2,
  x2 <> x1 ->
  (x1 |-> v1 ; x2 |-> v2 ; m) = (x2 |-> v2 ; x1 |-> v1 ; m).
Proof.
  intros A m x1 x2 v1 v2. unfold update.
  apply t_update_permute.
Qed.

(** Uma última coisa: para mapas parciais, é conveniente introduzir uma
    noção de inclusão de mapas, afirmando que todas as entradas de um
    mapa também estão presentes em outro: *)

Definition includedin {A : Type} (m m' : partial_map A) :=
  forall x v, m x = Some v -> m' x = Some v.

(** Podemos então mostrar que a atualização de mapas preserva a inclusão
    de mapas, isto é: *)

Lemma includedin_update : forall (A : Type) (m m' : partial_map A)
                                 (x : string) (vx : A),
  includedin m m' ->
  includedin (x |-> vx ; m) (x |-> vx ; m').
Proof.
  unfold includedin.
  intros A m m' x vx H.
  intros y vy.
  destruct (eqb_spec x y) as [Hxy | Hxy].
  - rewrite Hxy.
    rewrite update_eq. rewrite update_eq. intro H1. apply H1.
  - rewrite update_neq.
    + rewrite update_neq.
      * apply H.
      * apply Hxy.
    + apply Hxy.
Qed.

(** Essa propriedade é bastante útil para raciocinar sobre linguagens com
    ligação de variáveis -- por exemplo, o Cálculo Lambda Simplesmente
    Tipado, que veremos em _Programming Language Foundations_, onde mapas
    são usados para controlar quais variáveis do programa estão definidas
    em um dado escopo. *)