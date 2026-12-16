(* EQUIV *)

(* EQUIVALÊNCIA DE PROGRAMAS *)

Set Warnings "-notation-overridden".

From PLF Require Import Maps.
From Stdlib Require Import Bool.
From Stdlib Require Import Arith.
From Stdlib Require Import Init.Nat.
From Stdlib Require Import PeanoNat. Import Nat.
From Stdlib Require Import EqNat.
From Stdlib Require Import Lia.
From Stdlib Require Import List. Import ListNotations.
From Stdlib Require Import FunctionalExtensionality.
From PLF Require Export Imp.

(** Antes de começar: **)

(*  - Crie um diretório novo para este volume. Não tente misturar os arquivos deste 
      volume com os arquivos de Logical Foundations no mesmo diretório: o resultado 
      não vai deixar você feliz. 
      
      Você pode começar com um diretório vazio e preenchê-lo com os arquivos listados 
      abaixo (e outros conforme avançar), ou então baixar o arquivo .zip completo do 
      PLF e extraí-lo.

    - O novo diretório deve conter pelo menos os seguintes arquivos:

        - Imp.v (certifique-se de que seja o da distribuição do PLF, e não o do LF: 
          eles são ligeiramente diferentes);

        - Maps.v (idem);

        - Equiv.v (este arquivo);

        - _CoqProject, contendo a seguinte linha:

                        -Q . PLF

    - Se você vir erros como este...

            Compiled library PLF.Maps (in file .../plf/Maps.vo)
            makes inconsistent assumptions over library Rocq.Init.Logic...

      ...pode significar que algo deu errado nos passos acima. Rodar make clean (ou 
      remover manualmente tudo, exceto os arquivos .v e _CoqProject) pode ajudar.

    - Se você estiver usando o VSCode com a extensão VSCoq, vai querer abrir uma nova 
      janela no VSCode, clicar em Open Folder > plf e rodar make. Se receber um erro 
      como ''Cannot find a physical path...'', pode ser porque você não abriu a pasta 
      plf diretamente (em vez disso, abriu uma pasta que contém tanto lf quanto plf, 
      por exemplo). *)

(** Dicas para trabalhar nos exercícios: **)

(*  - A maioria das provas em Rocq que pedimos neste capítulo é semelhante às provas 
      que fornecemos. Antes de começar a trabalhar nos exercícios, reserve um tempo 
      para percorrer nossas provas (tanto de forma informal quanto no Rocq) e 
      certifique-se de entendê-las em detalhes. Isso vai poupar bastante esforço.

    - As provas em Rocq que estamos fazendo agora são complexas o suficiente para que 
      seja mais ou menos impossível concluí-las por tentativa e erro aleatória ou 
      indo no instinto (''seguindo o faro''). Você precisa começar com uma ideia 
      sobre por que a propriedade é verdadeira e de como a prova vai se desenvolver. 
      O melhor jeito de fazer isso é escrever pelo menos um rascunho de uma prova 
      informal no papel — algo que convença você intuitivamente de que o teorema é 
      verdadeiro — antes de começar a trabalhar na prova formal. Como alternativa, 
      chame um amigo e tente convencê-lo de que o teorema é verdadeiro; depois, tente 
      formalizar a sua explicação.

    - Use automação para economizar trabalho! As provas neste capítulo podem ficar 
      bem longas se você tentar escrever todos os casos explicitamente. *)

(*************************** Equivalência Comportamental ***************************)

(* Em um capítulo anterior, investigamos a correção de uma transformação de programa 
bem simples: a função optimize_0plus. A linguagem de programação que estávamos 
considerando era a primeira versão da linguagem de expressões aritméticas — sem 
variáveis —, então nesse cenário era muito fácil definir o que significa uma 
transformação de programa ser correta: ela sempre deveria produzir um programa que 
avalia para o mesmo número que o original. 

Para falar sobre a correção de transformações de programa para a linguagem completa 
Imp — em particular, a atribuição —, precisamos considerar o papel do estado mutável 
e desenvolver uma noção mais sofisticada de correção, que chamaremos de equivalência 
comportamental.

Por exemplo:

    - X + 2 é comportamentalmente equivalente a 1 + X + 1

    - X - X é comportamentalmente equivalente a 0

    - (X - 1) + 1 não é comportamentalmente equivalente a X *)

(*** Definições ***)

(* Para aexps e bexps com variáveis, a definição que queremos é clara: duas aexps ou 
bexps são ''comportamentalmente equivalentes'' se avaliarem para o mesmo resultado 
em todo estado. *)

Definition aequiv (a1 a2 : aexp) : Prop :=
  forall (st : state),
    aeval st a1 = aeval st a2.

Definition bequiv (b1 b2 : bexp) : Prop :=
  forall (st : state),
    beval st b1 = beval st b2.

(* Aqui estão alguns exemplos simples de equivalências de expressões aritméticas e 
booleanas. *)

Theorem aequiv_example:
  aequiv
    <{ X - X }>
    <{ 0 }>.
Proof.
  intros st. simpl. lia.
Qed.

Theorem bequiv_example:
  bequiv
    <{ X - X = 0 }>
    <{ true }>.
Proof.
  intros st. unfold beval.
  rewrite aequiv_example. reflexivity.
Qed.

(* Para comandos, a situação é um pouco mais sutil. Não podemos simplesmente dizer 
''dois comandos são comportamentalmente equivalentes se avaliam para o mesmo estado 
final sempre que são iniciados no mesmo estado inicial'', porque alguns comandos, 
quando executados em certos estados iniciais, não terminam em nenhum estado final!

Em vez disso, o que precisamos é o seguinte: dois comandos são comportamentalmente 
equivalentes se, para qualquer estado inicial dado, eles (1) ambos divergem ou então 
(2) ambos terminam no mesmo estado final. Uma forma compacta de expressar isso é: 
''se o primeiro termina em um estado específico, então o segundo também termina 
nesse estado, e vice-versa.'' *)

Definition cequiv (c1 c2 : com) : Prop :=
  forall (st st' : state),
    (st =[ c1 ]=> st') <-> (st =[ c2 ]=> st').

(*** Exemplos Simples ***)

(* Para exemplos de equivalência de comandos, vamos começar olhando para uma 
equivalência trivial envolvendo skip: *)

Theorem skip_left : forall c,
  cequiv
    <{ skip; c }>
    c.
Proof.
  (* TRABALHADO EM AULA *)
  intros c st st'.
  split; intros H.
  - (* -> *)
    inversion H. subst.
    inversion H2. subst.
    assumption.
  - (* <- *)
    apply E_Seq with st.
    + apply E_Skip.
    + assumption.
Qed.

(* Exercício *)
(* Prove que adicionar um skip após um comando também resulta em um programa 
equivalente. *)

Theorem skip_right : forall c,
  cequiv
    <{ c; skip }>
    c.
Proof.
  intros c st st'.
  split; intros H.
  - (* -> *)
    inversion H. subst.
    inversion H5. subst.
    assumption.
  - (* <- *)
    apply E_Seq with st'.
    + assumption.
    + apply E_Skip.
Qed.

(* Da mesma forma, aqui está uma equivalência simples que otimiza comandos if: *)

Theorem if_true_simple : forall c1 c2,
  cequiv
    <{ if true then c1 else c2 end }>
    c1.
Proof.
  intros c1 c2.
  split; intros H.
  - (* -> *)
    inversion H; subst.
    + assumption.
    + discriminate.
  - (* <- *)
    apply E_IfTrue.
    + reflexivity.
    + assumption. Qed.

(* Claro, nenhum programador escreveria uma condicional cuja condição seja 
literalmente true. (Pelo menos, nenhum programador humano — compiladores e 
pré-processadores de macros fazem esse tipo de coisa internamente o tempo todo!) Mas 
eles podem escrever uma cuja condição seja equivalente a true:

Teorema: Se b é equivalente a true, então if b then c1 else c2 end é equivalente a c1. 

Prova:

  - (→) Devemos mostrar, para todos st e st', que 
    se st =[ if b then c1 else c2 end ]=> st', então st =[ c1 ]=> st'. 
    Prossiga por casos nas regras que possivelmente poderiam ter sido usadas para 
    mostrar st =[ if b then c1 else c2 end ]=> st', a saber, E_IfTrue e E_IfFalse. 
    
    - Suponha que a regra final na derivação de st =[ if b then c1 else c2 end ]=> st' 
      tenha sido E_IfTrue. Temos então, pelas premissas de E_IfTrue, que 
      st =[ c1 ]=> st'. Isso é exatamente o que queríamos provar.

    - Por outro lado, suponha que a regra final na derivação de 
      st =[ if b then c1 else c2 end ]=> st' tenha sido E_IfFalse. Sabemos então que 
      beval st b = false e st =[ c2 ]=> st'. 
      Lembre-se de que b é equivalente a true, ou seja, forall st, 
      beval st b = beval st <{true}>. Em particular, isso significa que 
      beval st b = true, já que beval st <{true}> = true. Mas isso é uma contradição, 
      pois E_IfFalse exige que beval st b = false. Assim, a regra final não poderia ter 
      sido E_IfFalse.

  - (←) Devemos mostrar, para todos st e st', que se st =[ c1 ]=> st', então 
    st =[ if b then c1 else c2 end ]=> st'. 
    
    Como b é equivalente a true, sabemos que beval st b = beval st <{true}> = true. 
    Junto com a suposição de que st =[ c1 ]=> st', podemos aplicar E_IfTrue para 
    derivar st =[ if b then c1 else c2 end ]=> st'. ☐

Aqui está a versão formal desta prova: *)

Theorem if_true: forall b c1 c2,
  bequiv b <{true}> ->
  cequiv
    <{ if b then c1 else c2 end }>
    c1.
Proof.
  intros b c1 c2 Hb.
  split; intros H.
- (* -> *)
    inversion H; subst.
    + (* b avalia para true *)
      assumption.
    + (* b avalia para false (contradição) *)
      unfold bequiv in Hb. simpl in Hb.
      rewrite Hb in H5.
      discriminate.
- (* <- *)
    apply E_IfTrue; try assumption.
    unfold bequiv in Hb. simpl in Hb.
    apply Hb. Qed.

(* Exercício *)

Theorem if_false : forall b c1 c2,
  bequiv b <{false}> ->
  cequiv
    <{ if b then c1 else c2 end }>
    c2.
Proof.
  intros b c1 c2 Hb.
  split; intros H.
  - (* -> *)
    inversion H; subst.
    + (* b avalia para true (contradição) *)
      unfold bequiv in Hb. simpl in Hb. 
      rewrite Hb in H5. discriminate.
    + (* b avalia para false *)
      assumption.
  - (* <- *)
    apply E_IfFalse; try assumption.
    unfold bequiv in Hb. simpl in Hb.
    apply Hb.
Qed.

(* Mostre que podemos trocar os ramos de um if se também negarmos sua condição. *)

Theorem swap_if_branches : forall b c1 c2,
  cequiv
    <{ if b then c1 else c2 end }>
    <{ if ~ b then c2 else c1 end }>.
Proof.
  intros b c1 c2 st st'.
  split; intros H.
  - (* -> *)
    inversion H; subst.
    + (* b avalia para true *)
      apply E_IfFalse.
      * simpl. rewrite H5. reflexivity.
      * assumption.
    + (* b avalia para false *)
      apply E_IfTrue.
      * simpl. rewrite H5. reflexivity.
      * assumption.
  - (* <- *)
    inversion H; subst.
    + (* ~ b avalia para true (b é false) *)
      apply E_IfFalse.
      * simpl in H5. destruct (beval st b).
        -- discriminate.
        -- reflexivity.
      * assumption.
    + (* ~ b avalia para false (b é true) *)
      apply E_IfTrue.
      * simpl in H5. destruct (beval st b).
        -- reflexivity.
        -- discriminate.
      * assumption.
Qed.

(* Para laços while, podemos apresentar um par semelhante de teoremas. Um laço cuja 
guarda é equivalente a false é equivalente a skip, enquanto um laço cuja guarda é 
equivalente a true é equivalente a while true do skip end (ou qualquer outro programa 
que não termina).

O primeiro desses fatos é fácil. *)

Theorem while_false : forall b c,
  bequiv b <{false}> ->
  cequiv
    <{ while b do c end }>
    <{ skip }>.
Proof.
  intros b c Hb. split; intros H.
  - (* -> *)
    inversion H; subst.
    + (* E_WhileFalse *)
      apply E_Skip.
    + (* E_WhileTrue *)
      rewrite Hb in H2. discriminate.
  - (* <- *)
    inversion H. subst.
    apply E_WhileFalse.
    apply Hb. Qed.

(* Escreva uma prova informal de while_false. *)

(* Teorema: Se b é equivalente a false, então while b do c end é equivalente a skip.

Prova:

  - (→) Devemos mostrar, para todos st e st', que se st =[ while b do c end ]=> st', 
    então st =[ skip ]=> st'. 
    Prossiga por casos nas regras que possivelmente poderiam ter sido usadas para 
    mostrar st =[ while b do c end ]=> st', a saber, E_WhileFalse e E_WhileTrue.
    
    - Suponha que a regra final na derivação de st =[ while b do c end ]=> st' tenha 
      sido E_WhileFalse. Temos então, pelas premissas de E_WhileFalse, que beval st b 
      = false e st = st'. Como st = st', podemos aplicar E_Skip para concluir que 
      st =[ skip ]=> st'. Isso é exatamente o que queríamos provar.
      
    - Por outro lado, suponha que a regra final na derivação de st =[ while b do c 
      end ]=> st' tenha sido E_WhileTrue. Sabemos então que beval st b = true, 
      st =[ c ]=> st'' e st'' =[ while b do c end ]=> st' para algum estado st''. 
      Lembre-se de que b é equivalente a false, ou seja, forall st, beval st b = beval st 
      <{ false }>. Em particular, isso significa que beval st b = false, já que beval 
      st <{ false }> = false. Mas isso é uma contradição, pois E_WhileTrue exige que 
      beval st b = true. Assim, a regra final não poderia ter sido E_WhileTrue.
      
    - (←) Devemos mostrar, para todos st e st', que se st =[ skip ]=> st', então 
      st =[ while b do c end ]=> st'.
      
      Por E_Skip, sabemos que st = st'. Além disso, como b é equivalente a false, 
      temos beval st b = beval st <{ false }> = false. Junto com st = st', podemos 
      aplicar E_WhileFalse para derivar st =[ while b do c end ]=> st'. ☐ *)

(* Para provar o segundo fato, precisamos de um lema auxiliar afirmando que laços 
while cujas guardas são equivalentes a true nunca terminam.

Lema: Se b é equivalente a true, então não pode ser o caso que 
st =[ while b do c end ]=> st'.

Prova: Suponha que st =[ while b do c end ]=> st'. Mostramos, por indução na derivação 
de st =[ while b do c end ]=> st', que essa suposição leva a uma contradição. Os únicos 
dois casos a considerar são E_WhileFalse e E_WhileTrue; os demais são contraditórios.

  - Suponha que st =[ while b do c end ]=> st' seja provado usando a regra E_WhileFalse. 
    Então, por suposição, beval st b = false. Mas isso contradiz a suposição de que b 
    é equivalente a true.
    
  - Suponha que st =[ while b do c end ]=> st' seja provado usando a regra E_WhileTrue. 
    Devemos ter:
    1. beval st b = true, e 2. existe algum st0 tal que st =[ c ]=> st0 e 
    st0 =[ while b do c end ]=> st'. 3. Além disso, recebemos uma hipótese de indução 
    dizendo que st0 =[ while b do c end ]=> st' leva a uma contradição.
    
    Obtemos uma contradição a partir de 2 e 3. ☐ *)

Lemma while_true_nonterm : forall b c st st',
  bequiv b <{true}> ->
  ~( st =[ while b do c end ]=> st' ).
Proof.
  (* TRABALHADO EM AULA *)
  intros b c st st' Hb.
  intros H.
  remember <{ while b do c end }> as cw eqn:Heqcw.
  induction H;
  (* A maioria das regras não se aplica; nós as descartamos por inversão: *)
  inversion Heqcw; subst; clear Heqcw.
  (* Os dois casos interessantes são os de laços while: *)
- (* E_WhileFalse *) (* contraditório -- b é sempre verdadeiro! *)
    unfold bequiv in Hb.
    (* rewrite consegue instanciar o quantificador em st *)
    rewrite Hb in H. discriminate.
- (* E_WhileTrue *) (* imediato a partir da hipótese de indução (HI) *)
    apply IHceval2. reflexivity. Qed.

(* Exercício *)
(* Explique o que o lema while_true_nonterm significa em português. *)

(* Se a expressão booleana b é equivalente a true (ou seja, avalia para true em 
qualquer estado), então o laço while b do c end nunca termina a execução de um estado 
st para um estado st', qualquer que seja o corpo c. *)

(* Prove o seguinte teorema. Dica: Você vai querer usar while_true_nonterm aqui. *)

Theorem while_true : forall b c,
  bequiv b <{true}> ->
  cequiv
    <{ while b do c end }>
    <{ while true do skip end }>.
Proof.
  intros b c Hb st st'.
  split; intros H.
  - (* -> *)
    exfalso.
    apply while_true_nonterm with b c st st'.
    + assumption.
    + assumption.
  - (* <- *)
    exfalso.
    apply while_true_nonterm with (b := <{true}>) (c := <{skip}>) (st := st) (st' := st').
    + unfold bequiv. simpl. intros _. reflexivity.
    + assumption.
Qed.

(* Um fato mais interessante sobre comandos while é que qualquer número de cópias do 
corpo pode ser ''desenrolado'' (unrolled) sem alterar seu significado.

O desenrolamento de laços (loop unrolling) é uma transformação importante em qualquer 
compilador real, portanto sua corretude possui interesse que vai muito além do 
puramente acadêmico! *)

Theorem loop_unrolling : forall b c,
  cequiv
    <{ while b do c end }>
    <{ if b then c ; while b do c end else skip end }>.
Proof.
  (* TRABALHADO EM AULA *)
  intros b c st st'.
  split; intros Hce.
- (* -> *)
    inversion Hce; subst.
    + (* o laço não executa *)
      apply E_IfFalse.
      * assumption.
      * apply E_Skip.
    + (* o laço executa *)
      apply E_IfTrue.
      * assumption.
      * apply E_Seq with (st' := st'0).
        -- assumption.
        -- assumption.
- (* <- *)
    inversion Hce; subst.
    + (* o laço executa *)
      inversion H5; subst.
      apply E_WhileTrue with (st' := st'0).
      * assumption.
      * assumption.
      * assumption.
    + (* o laço não executa *)
      inversion H5; subst. apply E_WhileFalse. assumption. Qed.

(* Exercício *)

Theorem seq_assoc :forall c1 c2 c3,
  cequiv <{(c1;c2);c3}> <{c1;(c2;c3)}>.
Proof.
  intros c1 c2 c3 st st'.
  split; intros H.
  - (* -> *)
    inversion H; subst.
    inversion H2; subst.
    apply E_Seq with st'1.
    + assumption.
    + apply E_Seq with st'0.
      * assumption.
      * assumption.
  - (* <- *)
    inversion H; subst.
    inversion H5; subst.
    apply E_Seq with st'1.
    + apply E_Seq with st'0.
      * assumption.
      * assumption.
    + assumption.
Qed.

(* Provar propriedades de programas que envolvem atribuições é um dos lugares em que o 
fato de tratarmos a igualdade sobre estados do programa de forma extensional (por 
exemplo, x !-> m x ; m e m serem mapas iguais) se mostra útil. *)

Theorem identity_assignment : forall x,
  cequiv
    <{ x := x }>
    <{ skip }>.
Proof.
  intros.
  split; intro H; inversion H; subst; clear H.
  - (* -> *)
    rewrite t_update_same.
    apply E_Skip.
  - (* <- *)
    assert (Hx : st' =[ x := x ]=> (x !-> st' x ; st')).
    { apply E_Asgn. reflexivity. }
    rewrite t_update_same in Hx.
    apply Hx.
Qed.

(* Exercício *)

Theorem assign_aequiv : forall (X : string) (a : aexp),
  aequiv <{ X }> a ->
  cequiv <{ skip }> <{ X := a }>.
Proof.
  intros X a H st st'.
  split; intros Ha.
  - (* -> *)
    inversion Ha; subst.
    assert (Hst' : st' =[ X := a ]=> (X !-> st' X; st')). {
        apply E_Asgn. unfold aequiv in H.
        symmetry. apply H. }
    rewrite t_update_same in Hst'.
    apply Hst'.
  - (* <- *)
    inversion Ha; subst.
    unfold aequiv in H.
    rewrite <- H.
    rewrite t_update_same.
    apply E_Skip.
Qed.

(* Dados os seguintes programas, agrupe aqueles que são equivalentes em Imp. Sua 
resposta deve ser fornecida na forma de uma lista de listas, onde cada sublista 
representa um grupo de programas equivalentes. Por exemplo, se você acha que os 
programas (a) até (h) são todos equivalentes entre si, mas não a (i), sua resposta 
deve ser parecida com isto: 

       [ [prog_a;prog_b;prog_c;prog_d;prog_e;prog_f;prog_g;prog_h] ;
         [prog_i] ]
         
Escreva sua resposta abaixo na definição de equiv_classes. *)

Definition prog_a : com :=
  <{ while X > 0 do
       X := X + 1
     end }>.

Definition prog_b : com :=
  <{ if (X = 0) then
       X := X + 1;
       Y := 1
     else
       Y := 0
     end;
     X := X - Y;
     Y := 0 }>.

Definition prog_c : com :=
  <{ skip }> .

Definition prog_d : com :=
  <{ while X <> 0 do
       X := (X * Y) + 1
     end }>.

Definition prog_e : com :=
  <{ Y := 0 }>.

Definition prog_f : com :=
  <{ Y := X + 1;
     while X <> Y do
       Y := X + 1
     end }>.

Definition prog_g : com :=
  <{ while true do
       skip
     end }>.

Definition prog_h : com :=
  <{ while X <> X do
       X := X + 1
     end }>.

Definition prog_i : com :=
  <{ while X <> Y do
       X := Y + 1
     end }>.

Definition equiv_classes : list (list com) :=
  [ [prog_a; prog_d] ;
    [prog_b; prog_e] ;
    [prog_c; prog_h] ;
    [prog_f; prog_g] ;
    [prog_i] ].

(********************* Propriedades da Equivalência Comportamental ******************)

(* A seguir, consideramos algumas propriedades fundamentais da equivalência de programas. *)

(*** A Equivalência Comportamental é uma Equivalência ***)

(* Primeiro, vamos verificar se as equivalências sobre aexps, bexps e coms são 
realmente equivalências — isto é, se elas são reflexivas, simétricas e transitivas. As 
demonstrações são todas fáceis. *)

Lemma refl_aequiv : forall (a : aexp),
  aequiv a a.
Proof.
  intros a st. reflexivity. Qed.

Lemma sym_aequiv : forall (a1 a2 : aexp),
  aequiv a1 a2 -> aequiv a2 a1.
Proof.
  intros a1 a2 H. intros st. symmetry. apply H. Qed.

Lemma trans_aequiv : forall (a1 a2 a3 : aexp),
  aequiv a1 a2 -> aequiv a2 a3 -> aequiv a1 a3.
Proof.
  unfold aequiv. intros a1 a2 a3 H12 H23 st.
  rewrite (H12 st). rewrite (H23 st). reflexivity. Qed.

Lemma refl_bequiv : forall (b : bexp),
  bequiv b b.
Proof.
  unfold bequiv. intros b st. reflexivity. Qed.

Lemma sym_bequiv : forall (b1 b2 : bexp),
  bequiv b1 b2 -> bequiv b2 b1.
Proof.
  unfold bequiv. intros b1 b2 H. intros st. symmetry. apply H. Qed.

Lemma trans_bequiv : forall (b1 b2 b3 : bexp),
  bequiv b1 b2 -> bequiv b2 b3 -> bequiv b1 b3.
Proof.
  unfold bequiv. intros b1 b2 b3 H12 H23 st.
  rewrite (H12 st). rewrite (H23 st). reflexivity. Qed.

Lemma refl_cequiv : forall (c : com),
  cequiv c c.
Proof.
  unfold cequiv. intros c st st'. reflexivity. Qed.

Lemma sym_cequiv : forall (c1 c2 : com),
  cequiv c1 c2 -> cequiv c2 c1.
Proof.
  unfold cequiv. intros c1 c2 H st st'.
  rewrite H. reflexivity.
Qed.

Lemma trans_cequiv : forall (c1 c2 c3 : com),
  cequiv c1 c2 -> cequiv c2 c3 -> cequiv c1 c3.
Proof.
  unfold cequiv. intros c1 c2 c3 H12 H23 st st'.
  rewrite H12. apply H23.
Qed.

(*** A Equivalência Comportamental é uma Congruência ***)

(* De forma menos óbvia, a equivalência comportamental também é uma congruência. Ou 
seja, a equivalência de dois subprogramas implica a equivalência dos programas maiores 
nos quais eles estão embutidos: 
        
                aequiv a a'	 
          -------------------------
          cequiv (x := a) (x := a')	

                   cequiv c1 c1'	    
                   cequiv c2 c2'	 
        -------------------------------------
             cequiv (c1;c2) (c1';c2')
             
... e assim por diante para as outras formas de comandos.

(Note que estamos usando a notação de regras de inferência aqui não como parte de uma 
definição indutiva, mas simplesmente para escrever algumas implicações válidas em um 
formato legível. Nós provamos essas implicações abaixo.)

Veremos um exemplo concreto de por que essas propriedades de congruência são 
importantes na seção seguinte (na prova de fold_constants_com_sound), mas a ideia 
principal é que elas nos permitem substituir uma pequena parte de um programa grande 
por uma parte equivalente e saber que os programas grandes inteiros são equivalentes 
sem fazer uma prova explícita sobre as partes que não mudaram — ou seja, o ''ônus da 
prova'' de uma pequena alteração em um programa grande é proporcional ao tamanho da 
alteração, e não ao programa! *)

Theorem CAsgn_congruence : forall x a a',
  aequiv a a' ->
  cequiv <{x := a}> <{x := a'}>.
Proof.
  intros x a a' Heqv st st'.
  split; intros Hceval.
  - (* -> *)
    inversion Hceval. subst. apply E_Asgn.
    rewrite Heqv. reflexivity.
  - (* <- *)
    inversion Hceval. subst. apply E_Asgn.
    rewrite Heqv. reflexivity. Qed.

(* A propriedade de congruência para laços é um pouco mais interessante, pois exige 
indução.

Teorema: A equivalência é uma congruência para while — isto é, se b é equivalente a b' 
e c é equivalente a c', então while b do c end é equivalente a while b' do c' end. 

Prova: Suponha que b seja equivalente a b' e que c seja equivalente a c'. Devemos 
mostrar, para todos os estados st e st', que st =[ while b do c end ]=> st' se, e 
somente se, st =[ while b' do c' end ]=> st'. Consideramos as duas direções 
separadamente. 

  - (→) Mostramos que st =[ while b do c end ]=> st' implica 
    st =[ while b' do c' end ]=> st', por indução sobre uma derivação de 
    st =[ while b do c end ]=> st'. Os únicos casos não triviais ocorrem quando a 
    regra final na derivação é E_WhileFalse ou E_WhileTrue. 
    
      - E_WhileFalse: Nesse caso, a forma da regra nos dá beval st b = false e st = 
        st'. Mas então, como b e b' são equivalentes, temos beval st b' = false, e 
        E_WhileFalse se aplica, dando-nos st =[ while b' do c' end ]=> st', como 
        desejado.

      - E_WhileTrue: A forma da regra agora nos dá beval st b = true, com 
        st =[ c ]=> st'0 e st'0 =[ while b do c end ]=> st' para algum estado st'0, 
        com a hipótese de indução st'0 =[ while b' do c' end ]=> st'. 
        
        Como c e c' são equivalentes, sabemos que st =[ c' ]=> st'0. E como b e b' são 
        equivalentes, temos beval st b' = true. Agora E_WhileTrue se aplica, dando-nos 
        st =[ while b' do c' end ]=> st', como desejado. 
        
  - (<-) Similar. ☐ *)

Theorem CWhile_congruence : forall b b' c c',
  bequiv b b' -> cequiv c c' ->
  cequiv <{ while b do c end }> <{ while b' do c' end }>.
Proof.
  (* TRABALHADO EM AULA *)
  (* Provaremos uma direção em um ''assert''
     para reutilizá-la na recíproca. *)
  assert (A: forall (b b' : bexp) (c c' : com) (st st' : state),
             bequiv b b' -> cequiv c c' ->
             st =[ while b do c end ]=> st' ->
             st =[ while b' do c' end ]=> st').
  { unfold bequiv,cequiv.
    intros b b' c c' st st' Hbe Hc1e Hce.
    remember <{ while b do c end }> as cwhile
      eqn:Heqcwhile.
    induction Hce; inversion Heqcwhile; subst.
    + (* E_WhileFalse *)
      apply E_WhileFalse. rewrite <- Hbe. apply H.
    +  (* E_WhileTrue *)
      apply E_WhileTrue with (st' := st').
      * (* mostra que o laço executa *) rewrite <- Hbe. apply H.
      * (* execução do corpo *)
        apply (Hc1e st st'). apply Hce1.
      * (* execução subsequente do laço *)
        apply IHHce2. reflexivity. }

  intros. split.
- apply A; assumption.
- apply A.
    + apply sym_bequiv. assumption.
    + apply sym_cequiv. assumption.
Qed.

(* Exercício *)

Theorem CSeq_congruence : forall c1 c1' c2 c2',
  cequiv c1 c1' -> cequiv c2 c2' ->
  cequiv <{ c1;c2 }> <{ c1';c2' }>.
Proof.
  assert (A: forall c1 c1' c2 c2' st st',
             cequiv c1 c1' -> cequiv c2 c2' ->
              st =[ c1;c2 ]=> st' ->
              st =[ c1';c2' ]=> st').

  { 
    intros c1 c1' c2 c2' st st' H1 H2 H.
    inversion H; subst.
    apply E_Seq with st'0.
    - unfold cequiv in H1. rewrite <- H1. 
      assumption.
    - unfold cequiv in H2. rewrite <- H2.
      assumption.
  }
  intros. split.
  - apply A; assumption.
  - apply A; apply sym_cequiv; assumption.
Qed.

Theorem CIf_congruence : forall b b' c1 c1' c2 c2',
  bequiv b b' -> cequiv c1 c1' -> cequiv c2 c2' ->
  cequiv <{ if b then c1 else c2 end }>
         <{ if b' then c1' else c2' end }>.
Proof.
  assert (A: forall b b' c1 c1' c2 c2' st st',
             bequiv b b' -> cequiv c1 c1' -> cequiv c2 c2' ->
             st =[ if b then c1 else c2 end ]=> st' ->
             st =[ if b' then c1' else c2' end ]=> st').
  {
    intros b b' c1 c1' c2 c2' st st' Hb Hc1 Hc2 H.
    inversion H; subst.
    (* b avallia para true *)
    - apply E_IfTrue.
      + rewrite <- Hb. assumption.
      + unfold cequiv in Hc1. rewrite <- Hc1.
        assumption.
    - (* b avalia para false *)
      apply E_IfFalse.
      + rewrite <- Hb. assumption.
      + unfold cequiv in Hc2. rewrite <- Hc2. 
        assumption. }
  intros. split.
  - apply A; assumption.
  - apply A.
    + apply sym_bequiv. assumption.
    + apply sym_cequiv. assumption.
    + apply sym_cequiv. assumption.
Qed.

(* Por exemplo, aqui estão dois programas e uma prova de sua equivalência usando esses 
teoremas de congruência... *)

Example congruence_example:
  cequiv
    (* Programa 1: *)
    <{ X := 0;
       if X = 0 then Y := 0
       else Y := 42 end }>
    (* Programa 2: *)
    <{ X := 0;
       if X = 0 then Y := X - X (* <--- Mudou aqui *)
       else Y := 42 end }>.
Proof.
  apply CSeq_congruence.
  - apply refl_cequiv.
  - apply CIf_congruence.
    + apply refl_bequiv.
    + apply CAsgn_congruence. unfold aequiv. simpl.
      symmetry. apply sub_diag.
    + apply refl_cequiv.
Qed.

(* Exercício *)
(* Mostramos que a relação cequiv é tanto uma equivalência quanto uma congruência 
sobre comandos. Você consegue pensar em uma relação sobre comandos que seja uma 
equivalência, mas não uma congruência? Escreva a relação (formalmente), junto com um 
esboço informal de uma prova de que ela é uma equivalência e um contraexemplo 
mostrando que ela não é uma congruência. *)

(* Uma relação que é equivalência, mas não é congruência:
   c1 e c2 ''concordam sobre terminar em algum estado''. *)

Definition termina_alguma_vez (c : com) : Prop :=
  exists st st', st =[ c ]=> st'.

Definition mesma_terminacao (c1 c2 : com) : Prop :=
  termina_alguma_vez c1 <-> termina_alguma_vez c2.

(* É equivalência: herda reflexividade, simetria e transitividade do <->. *)

Lemma mesma_terminacao_refl : forall c, mesma_terminacao c c.
Proof.
  intros c. unfold mesma_terminacao. exact (iff_refl _).
Qed.

Lemma mesma_terminacao_sym : forall c1 c2,
  mesma_terminacao c1 c2 -> mesma_terminacao c2 c1.
Proof.
  intros c1 c2 H. unfold mesma_terminacao in *. exact (iff_sym H).
Qed.

Lemma mesma_terminacao_trans : forall c1 c2 c3,
  mesma_terminacao c1 c2 -> mesma_terminacao c2 c3 -> mesma_terminacao c1 c3.
Proof.
  intros c1 c2 c3 H12 H23. unfold mesma_terminacao in *.
  exact (iff_trans H12 H23).
Qed.

(* --- Lemas auxiliares --- *)

Lemma while_true_nao_termina : forall st st',
  ~ (st =[ while true do skip end ]=> st').
Proof.
  intros st st' Hterm.
  remember <{ while true do skip end }> as w eqn:Hw.
  induction Hterm; try discriminate Hw.
  - (* E_WhileFalse: true avaliaria para false *)
    inversion Hw; subst. simpl in *. discriminate.
  - (* E_WhileTrue *)
    apply IHHterm2. assumption.
Qed.

Lemma seq_inv : forall c1 c2 st st'',
  (st =[ c1; c2 ]=> st'') ->
  exists st', (st =[ c1 ]=> st') /\ (st' =[ c2 ]=> st'').
Proof.
  intros c1 c2 st st'' H.
  inversion H; subst.
  eexists. split; eassumption.
Qed.

Definition cmd_apos_X1 : com :=
  <{ X := 1; if X = 0 then skip else while true do skip end end}>.

Lemma if_apos_atribuicao_nao_termina : forall st st',
  ~ (st =[ cmd_apos_X1 ]=> st').
Proof.
  intros st st' H.
  apply seq_inv in H. destruct H as [st1 [Hatrib Hif]].
  inversion Hatrib; subst.
  inversion Hif; subst.
  - (* ramo then: depois de X := 1, o teste X = 0 é falso *)
    simpl in *. discriminate.
  - (* ramo else: cai no while true do skip *)
    match goal with
    | [ Hw : ceval _ _ _ |- _ ] => exact (while_true_nao_termina _ _ Hw)
    end.
Qed.

(* --- O contraexemplo --- *)

Theorem mesma_terminacao_nao_e_congruencia :
  exists c1 c2,
    mesma_terminacao c1 c2 /\
    ~ mesma_terminacao <{ X := 1; c1 }> <{ X := 1; c2 }>.
Proof.
  exists <{ skip }>, <{ if X = 0 then skip else while true do skip end end}>.
  split.
  - (* ambos terminam em algum estado (o if, a partir de empty_st, onde X = 0) *)
    unfold mesma_terminacao, termina_alguma_vez. split; intros _.
    + exists empty_st, empty_st.
      apply E_IfTrue; [ reflexivity | apply E_Skip ].
    + exists empty_st, empty_st. apply E_Skip.
  - (* mas, depois de X := 1, o lado direito nunca termina *)
    unfold mesma_terminacao. intros [Hesq_dir _].
    assert (Hesq : termina_alguma_vez <{ X := 1; skip }>).
    { unfold termina_alguma_vez.
      exists empty_st, (X !-> 1; empty_st).
      apply E_Seq with (X !-> 1; empty_st).
      - apply E_Asgn. reflexivity.
      - apply E_Skip. }
    destruct (Hesq_dir Hesq) as [st [st' Hd]].
    exact (if_apos_atribuicao_nao_termina st st' Hd).
Qed.

(* Esboço informal:
   - É equivalência: termina_alguma_vez c1 <-> termina_alguma_vez c2 é uma
     bi-implicação entre duas proposições, e <-> é reflexiva, simétrica e
     transitiva.
   - Não é congruência: skip e (if X = 0 then skip else while true do skip end)
     terminam em algum estado (o segundo a partir de X = 0). Mas, no contexto
     (X := 1; [ ]), o primeiro ainda termina, enquanto o segundo sempre cai
     no while true e nunca termina. *)

(**************************** Transformações de Programas ***************************)

(* Uma transformação de programa é uma função que recebe um programa como entrada e 
produz um programa modificado como saída. Otimizações de compilador, como constant 
folding (propagação/dobramento de constantes), são exemplos canônicos, mas existem 
muitos outros.

Uma transformação de programa é correta (sound) se ela preserva o comportamento do 
programa original. *)

Definition atrans_sound (atrans : aexp -> aexp) : Prop :=
  forall (a : aexp),
    aequiv a (atrans a).

Definition btrans_sound (btrans : bexp -> bexp) : Prop :=
  forall (b : bexp),
    bequiv b (btrans b).

Definition ctrans_sound (ctrans : com -> com) : Prop :=
  forall (c : com),
    cequiv c (ctrans c).

(*** A Transformação de Constant Folding ***)

(* Uma expressão é constante se não contiver referências a variáveis.

Constant folding é uma otimização que encontra expressões constantes e as substitui 
pelos seus valores. *)

Fixpoint fold_constants_aexp (a : aexp) : aexp :=
  match a with
  | ANum n => ANum n
  | AId x => AId x
  | <{ a1 + a2 }> =>
    match (fold_constants_aexp a1,
           fold_constants_aexp a2)
    with
    | (ANum n1, ANum n2) => ANum (n1 + n2)
    | (a1', a2') => <{ a1' + a2' }>
    end
  | <{ a1 - a2 }> =>
    match (fold_constants_aexp a1,
           fold_constants_aexp a2)
    with
    | (ANum n1, ANum n2) => ANum (n1 - n2)
    | (a1', a2') => <{ a1' - a2' }>
    end
  | <{ a1 * a2 }> =>
    match (fold_constants_aexp a1,
           fold_constants_aexp a2)
    with
    | (ANum n1, ANum n2) => ANum (n1 * n2)
    | (a1', a2') => <{ a1' * a2' }>
    end
  end.

Example fold_aexp_ex1 :
    fold_constants_aexp <{ (1 + 2) * X }>
  = <{ 3 * X }>.
Proof. reflexivity. Qed.

(* Note que esta versão de constant folding não faz outras coisas ''óbvias'', como 
eliminar adições triviais (por exemplo, reescrever 0 + X apenas para X): estamos 
focando em uma única otimização por questão de simplicidade.

Não é difícil incorporar outras formas de simplificar expressões — as definições e as 
provas apenas ficam mais longas. Veremos algumas nos exercícios. *)

Example fold_aexp_ex2 :
  fold_constants_aexp <{ X - ((0 * 6) + Y) }> = <{ X - (0 + Y) }>.
Proof. reflexivity. Qed.

(* Não apenas podemos elevar fold_constants_aexp para expressões booleanas (bexp, nos 
casos BEq, BNeq e BLe); também podemos procurar expressões booleanas constantes e 
avaliá-las diretamente no lugar. *)

Fixpoint fold_constants_bexp (b : bexp) : bexp :=
  match b with
  | <{true}> => <{true}>
  | <{false}> => <{false}>
  | <{ a1 = a2 }> =>
      match (fold_constants_aexp a1,
             fold_constants_aexp a2) with
      | (ANum n1, ANum n2) =>
          if n1 =? n2 then <{true}> else <{false}>
      | (a1', a2') =>
          <{ a1' = a2' }>
      end
  | <{ a1 <> a2 }> =>
      match (fold_constants_aexp a1,
             fold_constants_aexp a2) with
      | (ANum n1, ANum n2) =>
          if negb (n1 =? n2) then <{true}> else <{false}>
      | (a1', a2') =>
          <{ a1' <> a2' }>
      end
  | <{ a1 <= a2 }> =>
      match (fold_constants_aexp a1,
             fold_constants_aexp a2) with
      | (ANum n1, ANum n2) =>
          if n1 <=? n2 then <{true}> else <{false}>
      | (a1', a2') =>
          <{ a1' <= a2' }>
      end
  | <{ a1 > a2 }> =>
      match (fold_constants_aexp a1,
             fold_constants_aexp a2) with
      | (ANum n1, ANum n2) =>
          if n1 <=? n2 then <{false}> else <{true}>
      | (a1', a2') =>
          <{ a1' > a2' }>
      end
  | <{ ~ b1 }> =>
      match (fold_constants_bexp b1) with
      | <{true}> => <{false}>
      | <{false}> => <{true}>
      | b1' => <{ ~ b1' }>
      end
  | <{ b1 && b2 }> =>
      match (fold_constants_bexp b1,
             fold_constants_bexp b2) with
      | (<{true}>, <{true}>) => <{true}>
      | (<{true}>, <{false}>) => <{false}>
      | (<{false}>, <{true}>) => <{false}>
      | (<{false}>, <{false}>) => <{false}>
      | (b1', b2') => <{ b1' && b2' }>
      end
  end.

Example fold_bexp_ex1 :
  fold_constants_bexp <{ true && ~(false && true) }>
  = <{ true }>.
Proof. reflexivity. Qed.

Example fold_bexp_ex2 :
  fold_constants_bexp <{ (X = Y) && (0 = (2 - (1 + 1))) }>
  = <{ (X = Y) && true }>.
Proof. reflexivity. Qed.

(* Para dobrar constantes (fold constants) em um comando, nós simplesmente aplicamos 
as funções de dobramento apropriadas em todas as expressões embutidas nele. *)

Fixpoint fold_constants_com (c : com) : com :=
  match c with
  | <{ skip }> =>
      <{ skip }>
  | <{ x := a }> =>
      <{ x := (fold_constants_aexp a) }>
  | <{ c1 ; c2 }> =>
      <{ fold_constants_com c1 ; fold_constants_com c2 }>
  | <{ if b then c1 else c2 end }> =>
      match fold_constants_bexp b with
      | <{true}> => fold_constants_com c1
      | <{false}> => fold_constants_com c2
      | b' => <{ if b' then fold_constants_com c1
                       else fold_constants_com c2 end}>
      end
  | <{ while b do c1 end }> =>
      match fold_constants_bexp b with
      | <{true}> => <{ while true do skip end }>
      | <{false}> => <{ skip }>
      | b' => <{ while b' do (fold_constants_com c1) end }>
      end
  end.

Example fold_com_ex1 :
  fold_constants_com
    (* Programa original: *)
    <{ X := 4 + 5;
       Y := X - 3;
       if (X - Y) = (2 + 4) then skip
       else Y := 0 end;
       if 0 <= (4 - (2 + 1)) then Y := 0
       else skip end;
       while Y = 0 do
         X := X + 1
       end }>
  = (* Após constant folding: *)
    <{ X := 9;
       Y := X - 3;
       if (X - Y) = 6 then skip
       else Y := 0 end;
       Y := 0;
       while Y = 0 do
         X := X + 1
       end }>.
Proof. reflexivity. Qed.

(*** Correção (Soundness) do Constant Folding ***)

(* Agora precisamos mostrar que o que fizemos está correto.

Aqui está a prova para expressões aritméticas: *)

Theorem fold_constants_aexp_sound :
  atrans_sound fold_constants_aexp.
Proof.
  unfold atrans_sound. intros a. unfold aequiv. intros st.
  induction a; simpl;
    (* ANum e AId seguem imediatamente *)
    try reflexivity;
    (* APlus, AMinus e AMult seguem da IH
       e da observação de que
              aeval st (<{ a1 + a2 }>)
            = ANum ((aeval st a1) + (aeval st a2))
            = aeval st (ANum ((aeval st a1) + (aeval st a2)))
       (e de forma semelhante para AMinus/subtração e AMult/multiplicação) *)
    try (destruct (fold_constants_aexp a1);
         destruct (fold_constants_aexp a2);
         rewrite IHa1; rewrite IHa2; reflexivity). Qed.

(* Exercício *)
(* Aqui está uma prova informal do caso BEq do argumento de correção (soundness) para 
o constant folding de expressões booleanas. Leia-a com atenção e compare-a com a 
prova formal que vem a seguir. Em seguida, preencha o caso BLe da prova formal (sem 
olhar para o caso BEq, se possível).

Teorema: A função de constant folding para booleanos, fold_constants_bexp, é correta 
(sound).

Prova: Devemos mostrar que b é equivalente a fold_constants_bexp b, para todas as 
expressões booleanas b. Procedemos por indução sobre b. Mostramos apenas o caso em 
que b tem a forma a1 = a2.

Nesse caso, devemos mostrar

      beval st <{ a1 = a2 }>
    = beval st (fold_constants_bexp <{ a1 = a2 }>).

Há dois casos a considerar:

  - Primeiro, suponha que fold_constants_aexp a1 = ANum n1 e fold_constants_aexp a2 = 
    ANum n2 para algum n1 e n2.

    Nesse caso, temos

              fold_constants_bexp <{ a1 = a2 }>
            = if n1 =? n2 then <{true}> else <{false}>

    e

               beval st <{a1 = a2}>
             = (aeval st a1) =? (aeval st a2).

    Pela correção do constant folding para expressões aritméticas (Lema 
    fold_constants_aexp_sound), sabemos que

                aeval st a1
              = aeval st (fold_constants_aexp a1)
              = aeval st (ANum n1)
              = n1
    e


                aeval st a2
              = aeval st (fold_constants_aexp a2)
              = aeval st (ANum n2)
              = n2,

    então


                beval st <{a1 = a2}>
              = (aeval a1) =? (aeval a2)
              = n1 =? n2.

    Além disso, é fácil ver (considerando os casos n1 = n2 e n1 ≠ n2 separadamente) que


               beval st (if n1 =? n2 then <{true}> else <{false}>)
            = if n1 =? n2 then beval st <{true}> else beval st <{false}>
            = if n1 =? n2 then true else false
            = n1 =? n2.

    Portanto,

                beval st (<{ a1 = a2 }>)
              = n1 =? n2
              = beval st (if n1 =? n2 then <{true}> else <{false}>),

    como queríamos demonstrar.

    - Caso contrário, um dentre fold_constants_aexp a1 e fold_constants_aexp a2 não é 
      uma constante. Nesse caso, devemos mostrar


                beval st <{a1 = a2}>
              = beval st (<{ (fold_constants_aexp a1) =
                             (fold_constants_aexp a2) }>),

    o que, pela definição de beval, é o mesmo que mostrar


                (aeval st a1) =? (aeval st a2)
              = (aeval st (fold_constants_aexp a1)) =?
                        (aeval st (fold_constants_aexp a2)).

    Mas a correção do constant folding para expressões aritméticas 
    (fold_constants_aexp_sound) nos dá

                aeval st a1 = aeval st (fold_constants_aexp a1)
                aeval st a2 = aeval st (fold_constants_aexp a2),

    completando o caso. ☐ *)

Theorem fold_constants_bexp_sound:
  btrans_sound fold_constants_bexp.
Proof.
  unfold btrans_sound. intros b. unfold bequiv. intros st.
  induction b;
    (* true e false são imediatos *)
    try reflexivity.
- (* BEq *)
    simpl.
    remember (fold_constants_aexp a1) as a1' eqn:Heqa1'.
    remember (fold_constants_aexp a2) as a2' eqn:Heqa2'.
    replace (aeval st a1) with (aeval st a1') by
       (subst a1'; rewrite <- fold_constants_aexp_sound; reflexivity).
    replace (aeval st a2) with (aeval st a2') by
       (subst a2'; rewrite <- fold_constants_aexp_sound; reflexivity).
    destruct a1'; destruct a2'; try reflexivity.
    (* O único caso interessante é quando tanto a1 quanto a2
       viram constantes após dobrar *)
      simpl. destruct (n =? n0); reflexivity.
- (* BNeq *)
    simpl.
    remember (fold_constants_aexp a1) as a1' eqn:Heqa1'.
    remember (fold_constants_aexp a2) as a2' eqn:Heqa2'.
    replace (aeval st a1) with (aeval st a1') by
       (subst a1'; rewrite <- fold_constants_aexp_sound; reflexivity).
    replace (aeval st a2) with (aeval st a2') by
       (subst a2'; rewrite <- fold_constants_aexp_sound; reflexivity).
    destruct a1'; destruct a2'; try reflexivity.
    (* O único caso interessante é quando tanto a1 quanto a2
       viram constantes após dobrar *)
      simpl. destruct (n =? n0); reflexivity.
- (* BLe *)
    simpl.
    remember (fold_constants_aexp a1) as a1' eqn:Heqa1'.
    remember (fold_constants_aexp a2) as a2' eqn:Heqa2'.
    replace (aeval st a1) with (aeval st a1') by
       (subst a1'; rewrite <- fold_constants_aexp_sound; reflexivity).
    replace (aeval st a2) with (aeval st a2') by
       (subst a2'; rewrite <- fold_constants_aexp_sound; reflexivity).
    destruct a1'; destruct a2'; try reflexivity.
      simpl. destruct (n <=? n0); reflexivity.
- (* BGt *)
    simpl.
    remember (fold_constants_aexp a1) as a1' eqn:Heqa1'.
    remember (fold_constants_aexp a2) as a2' eqn:Heqa2'.
    replace (aeval st a1) with (aeval st a1') by
       (subst a1'; rewrite <- fold_constants_aexp_sound; reflexivity).
    replace (aeval st a2) with (aeval st a2') by
       (subst a2'; rewrite <- fold_constants_aexp_sound; reflexivity).
    destruct a1'; destruct a2'; try reflexivity.
      simpl. destruct (n <=? n0); reflexivity.
- (* BNot *)
    simpl. remember (fold_constants_bexp b) as b' eqn:Heqb'.
    rewrite IHb.
    destruct b'; reflexivity.
- (* BAnd *)
    simpl.
    remember (fold_constants_bexp b1) as b1' eqn:Heqb1'.
    remember (fold_constants_bexp b2) as b2' eqn:Heqb2'.
    rewrite IHb1. rewrite IHb2.
    destruct b1'; destruct b2'; reflexivity.
Qed.

(* Exercício *)
(* Complete o caso do while da seguinte prova. *)

Theorem fold_constants_com_sound :
  ctrans_sound fold_constants_com.
Proof.
  unfold ctrans_sound. intros c.
  induction c; simpl.
- (* skip *) apply refl_cequiv.
- (* := *) apply CAsgn_congruence.
              apply fold_constants_aexp_sound.
- (* ; *) apply CSeq_congruence; assumption.
- (* if *)
    assert (bequiv b (fold_constants_bexp b)). {
      apply fold_constants_bexp_sound. }
    destruct (fold_constants_bexp b) eqn:Heqb;
      try (apply CIf_congruence; assumption).
      (* (Se a otimização não eliminar o if, então o
          resultado é fácil de provar a partir da IH [Hipótese de Indução] e de
          fold_constants_bexp_sound.) *)
    + (* b sempre verdadeiro *)
      apply trans_cequiv with c1; try assumption.
      apply if_true; assumption.
    + (* b sempre falso *)
      apply trans_cequiv with c2; try assumption.
      apply if_false; assumption.
- (* while *)
    assert (bequiv b (fold_constants_bexp b)). {
      apply fold_constants_bexp_sound. }
    destruct (fold_constants_bexp b) eqn:Heqb;
      try (apply CWhile_congruence; assumption).
    + apply while_true; assumption.
    + apply while_false; assumption.
Qed.

(*** Corretude da Eliminação de (0 + n), Revisitada ***)

(* Exercício *)
(* Lembre-se da definição de optimize_0plus do capítulo Imp de Logical Foundations: 

    Fixpoint optimize_0plus (a:aexp) : aexp :=
      match a with
      | ANum n ⇒
          ANum n
      | <{ 0 + a2 }> ⇒
          optimize_0plus a2
      | <{ a1 + a2 }> ⇒
          <{ (optimize_0plus a1) + (optimize_0plus a2) }>
      | <{ a1 - a2 }> ⇒
          <{ (optimize_0plus a1) - (optimize_0plus a2) }>
      | <{ a1 × a2 }> ⇒
          <{ (optimize_0plus a1) × (optimize_0plus a2) }>
      end.
    
Note que essa função é definida sobre a versão antiga de aexps, sem estados.

Escreva uma nova versão dessa função que trate variáveis (deixando-as inalteradas), além 
de versões análogas para bexps e comandos: 

     optimize_0plus_aexp
     optimize_0plus_bexp
     optimize_0plus_com *)

Fixpoint optimize_0plus_aexp (a : aexp) : aexp :=
  match a with 
  | ANum n =>
      ANum n
  | AId s =>
      AId s
  | <{ 0 + a2 }> =>
      optimize_0plus_aexp a2
  | <{ a1 + a2 }> =>
      <{ (optimize_0plus_aexp a1) + (optimize_0plus_aexp a2) }>
  | <{ a1 - a2 }> =>
      <{ (optimize_0plus_aexp a1) - (optimize_0plus_aexp a2) }>
  | <{ a1 * a2 }> =>
      <{ (optimize_0plus_aexp a1) * (optimize_0plus_aexp a2) }>
  end.

Fixpoint optimize_0plus_bexp (b : bexp) : bexp :=
  match b with
  | BTrue =>
      BTrue
  | BFalse =>
      BFalse
  | BEq a1 a2 =>
      BEq (optimize_0plus_aexp a1) (optimize_0plus_aexp a2)
  | BNeq a1 a2 =>
      BNeq (optimize_0plus_aexp a1) (optimize_0plus_aexp a2)
  | BLe a1 a2 =>
      BLe (optimize_0plus_aexp a1) (optimize_0plus_aexp a2)
  | BGt a1 a2 =>
      BGt (optimize_0plus_aexp a1) (optimize_0plus_aexp a2)
  | BNot b1 =>
     BNot (optimize_0plus_bexp b1)
  | BAnd b1 b2 =>
     BAnd (optimize_0plus_bexp b1) (optimize_0plus_bexp b2)
  end.
    
Fixpoint optimize_0plus_com (c : com) : com :=
  match c with 
  | CSkip =>
      CSkip
  | CAsgn s a =>
      CAsgn s (optimize_0plus_aexp a)
  | CSeq c1 c2 =>
      CSeq (optimize_0plus_com c1) (optimize_0plus_com c2)
  | CIf b c1 c2 =>
      CIf (optimize_0plus_bexp b) (optimize_0plus_com c1) (optimize_0plus_com c2)
  | CWhile b c =>
      CWhile (optimize_0plus_bexp b) (optimize_0plus_com c)
  end.

Example test_optimize_0plus:
    optimize_0plus_com
       <{ while X <> 0 do X := 0 + X - 1 end }>
  = <{ while X <> 0 do X := X - 1 end }>.
Proof.
  reflexivity.
Qed.

(* Prove que essas três funções são corretas, assim como fizemos para fold_constants_×. 
Certifique-se de usar os lemas de congruência na prova de optimize_0plus_com — caso 
contrário, ela ficará longa! *)

Theorem optimize_0plus_aexp_sound:
  atrans_sound optimize_0plus_aexp.
Proof.
  unfold atrans_sound. intros a. unfold aequiv. intros st.
  induction a; simpl;
    try reflexivity;
    try (rewrite IHa1; rewrite IHa2; reflexivity).
    (* APlus *)
    destruct a1; try (rewrite IHa1; rewrite IHa2; reflexivity);
       (* a1 = ANum n *)
    destruct n; simpl; rewrite IHa2; reflexivity.    
Qed.

Theorem optimize_0plus_bexp_sound :
  btrans_sound optimize_0plus_bexp.
Proof.
  unfold btrans_sound. intros b. unfold bequiv. intros st.
  induction b; simpl;
  try reflexivity; (* resolve BTrue e BFalse *)
  try (rewrite <- (optimize_0plus_aexp_sound a1 st);
    rewrite <- (optimize_0plus_aexp_sound a2 st);
    reflexivity).
  try (rewrite IHb; reflexivity). (* Resolve BNot *)
  (* Reslove BAnd *)
  rewrite IHb1, IHb2; reflexivity.
Qed.

Theorem optimize_0plus_com_sound :
  ctrans_sound optimize_0plus_com.
Proof.
  unfold ctrans_sound. intros c. induction c; simpl.
  - (* Skip *) apply refl_cequiv.
  - (* := *) apply CAsgn_congruence.
              apply optimize_0plus_aexp_sound.
  - (* ; *) apply CSeq_congruence; assumption.
  - (* if *)
    apply CIf_congruence; try assumption.
    apply optimize_0plus_bexp_sound.
- (* while *)
    apply CWhile_congruence; try assumption.
    apply optimize_0plus_bexp_sound.
Qed.

(* Por fim, vamos definir um otimizador composto sobre comandos que primeiro dobra 
constantes (usando fold_constants_com) e depois elimina termos 0 + n (usando 
optimize_0plus_com). *)

Definition optimizer (c : com) := optimize_0plus_com (fold_constants_com c).

(* Prove que esse otimizador é correto *)

Theorem optimizer_sound :
  ctrans_sound optimizer.
Proof.
  unfold optimizer, ctrans_sound. 
  intros c. 
  apply trans_cequiv with (fold_constants_com c).
  - apply fold_constants_com_sound.
  - apply optimize_0plus_com_sound.
Qed.
    
(******************************* Provando Desequivalência ***************************)

(* A seguir, vamos analisar alguns programas que não são equivalentes.

Suponha que c1 seja um comando da forma

  X := a1; Y := a2

e c2 seja o comando

  X := a1; Y := a2'

onde a2' é formado substituindo a1 em todas as ocorrências de X em a2.

Por exemplo, c1 e c2 poderiam ser:

  c1  =  (X := 42 + 53;
          Y := Y + X)

  c2  =  (X := 42 + 53;
          Y := Y + (42 + 53))

Claramente, esses c1 e c2 em particular são equivalentes. Isso vale em geral?

Veremos em um instante que não, mas vale a pena parar agora e ver se você consegue 
encontrar um contraexemplo por conta própria.

Mais formalmente, aqui está a função que substitui uma expressão aritmética u em cada 
ocorrência de uma dada variável x em outra expressão a: *)

Fixpoint subst_aexp (x : string) (u : aexp) (a : aexp) : aexp :=
  match a with
  | ANum n =>
      ANum n
  | AId x' =>
      if String.eqb x x' then u else AId x'
  | <{ a1 + a2 }> =>
      <{ (subst_aexp x u a1) + (subst_aexp x u a2) }>
  | <{ a1 - a2 }> =>
      <{ (subst_aexp x u a1) - (subst_aexp x u a2) }>
  | <{ a1 * a2 }> =>
      <{ (subst_aexp x u a1) * (subst_aexp x u a2) }>
  end.

Example subst_aexp_ex :
  subst_aexp X <{42 + 53}> <{Y + X}>
  = <{ Y + (42 + 53)}>.
Proof. simpl. reflexivity. Qed.

(* E aqui está a propriedade que nos interessa, que afirma que os comandos c1 e c2, 
conforme descrito acima, são sempre equivalentes. *)

Definition subst_equiv_property : Prop := forall x1 x2 a1 a2,
  cequiv <{ x1 := a1; x2 := a2 }>
         <{ x1 := a1; x2 := subst_aexp x1 a1 a2 }>.

(* Infelizmente, a propriedade nem sempre se mantém válida.

Aqui está um contraexemplo:

  X := X + 1; Y := X

Se realizarmos a substituição, obtemos

  X := X + 1; Y := X + 1

o que claramente não é equivalente. *)

Theorem subst_inequiv :
  ~ subst_equiv_property.
Proof.
  unfold subst_equiv_property.
  intros Contra.
  (* Aqui está o contraexemplo: assumir que subst_equiv_property
     é válida nos permite provar que esses dois programas são
     equivalentes... *)
  remember <{ X := X + 1;
              Y := X }>
      as c1.
  remember <{ X := X + 1;
              Y := X + 1 }>
      as c2.
  assert (cequiv c1 c2) by (subst; apply Contra).
  clear Contra.
  (* ... nos permite mostrar que o comando c2 pode terminar
     em dois estados finais diferentes:
        st1 = (Y !-> 1 ; X !-> 1)
        st2 = (Y !-> 2 ; X !-> 1). *)
  remember (Y !-> 1 ; X !-> 1) as st1.
  remember (Y !-> 2 ; X !-> 1) as st2.
  assert (H1 : empty_st =[ c1 ]=> st1);
  assert (H2 : empty_st =[ c2 ]=> st2);
  try (subst;
       apply E_Seq with (st' := (X !-> 1));
       apply E_Asgn; reflexivity).
  clear Heqc1 Heqc2.
  apply H in H1.
  clear H.
  (* Por fim, usamos o fato de que a avaliação é determinística
     para obter uma contradição. *)
  assert (Hcontra : st1 = st2)
    by (apply (ceval_deterministic c2 empty_st); assumption).
  clear H1 H2.
  assert (Hcontra' : st1 Y = st2 Y)
    by (rewrite Hcontra; reflexivity).
  subst. discriminate. Qed.

(* Exercício *)
(* A equivalência que tínhamos em mente acima não era um completo absurdo — 
na verdade, estava quase certa. Para torná-la correta, só precisamos excluir o caso 
em que a variável X ocorre no lado direito da primeira instrução de atribuição. *)

Inductive var_not_used_in_aexp (x : string) : aexp -> Prop :=
  | VNUNum : forall n, var_not_used_in_aexp x (ANum n)
  | VNUId : forall y, x <> y -> var_not_used_in_aexp x (AId y)
  | VNUPlus : forall a1 a2,
      var_not_used_in_aexp x a1 ->
      var_not_used_in_aexp x a2 ->
      var_not_used_in_aexp x (<{ a1 + a2 }>)
  | VNUMinus : forall a1 a2,
      var_not_used_in_aexp x a1 ->
      var_not_used_in_aexp x a2 ->
      var_not_used_in_aexp x (<{ a1 - a2 }>)
  | VNUMult : forall a1 a2,
      var_not_used_in_aexp x a1 ->
      var_not_used_in_aexp x a2 ->
      var_not_used_in_aexp x (<{ a1 * a2 }>).
      
Lemma aeval_weakening : forall x st a ni,
  var_not_used_in_aexp x a ->
  aeval (x !-> ni ; st) a = aeval st a.
Proof.
  intros x st a ni H.
   induction H as 
   [n | y | a1 a2 Ha1 IHa1 Ha2 IHa2 |
    a1 a2 Ha1 IHa1 Ha2 IHa2 |
    a1 a2 Ha1 IHa1 Ha2 IHa2]; simpl;
   (* Casos Plus, Minus e Mult *)
    try (rewrite IHa1, 
    IHa2; reflexivity).
  - (* VNUNum *) 
    reflexivity.
  - (* VNUId *)
    unfold t_update. 
    rewrite <- String.eqb_neq in H. 
    rewrite H. reflexivity.
Qed.

(* Usando var_not_used_in_aexp, formalize e prove uma versão correta de 
subst_equiv_property. *)

Definition subst_equiv_property' : Prop := forall x1 x2 a1 a2,
  var_not_used_in_aexp x1 a1 -> cequiv <{ x1 := a1; x2 := a2 }>
         <{ x1 := a1; x2 := subst_aexp x1 a1 a2 }>.

Theorem subst_equiv_correct:
   subst_equiv_property'.
Proof.
  unfold subst_equiv_property', cequiv.
  intros x1 x2 a1 a2 H st st'.
  assert (Hsubst : aeval (x1 !-> aeval st a1; st) (subst_aexp x1 a1 a2) =
                   aeval (x1 !-> aeval st a1; st) a2).
  { induction a2; simpl;
    try (rewrite IHa2_1, IHa2_2; reflexivity).
    - (* ANum *) reflexivity.
    - (* AId *)
      destruct (x1 =? x)%string eqn:E.
      + apply String.eqb_eq in E; subst.
        rewrite aeval_weakening; auto.
        unfold t_update. rewrite String.eqb_refl. reflexivity.
      + simpl. reflexivity. }
  split; intros Heval;
  inversion Heval; subst;
  inversion H2; subst;
  inversion H5; subst;
  apply E_Seq with (x1 !-> aeval st a1; st).
  - (* -> : avalia x1 := a1 até o estado intermediário *)
    apply E_Asgn. reflexivity.
  - (* -> : avalia x2 := subst_aexp x1 a1 a2 usando a equivalência aritmética *)
    apply E_Asgn. apply Hsubst.
  - (* <- : avalia x1 := a1 até o estado intermediário *)
    apply E_Asgn. reflexivity.
  - (* <- : avalia x2 := a2 usando a equivalência aritmética invertida *)
    apply E_Asgn. symmetry. apply Hsubst.
Qed.

(* Exercício *)
(* Prove que um loop infinito não é equivalente a skip. *)

Theorem inequiv_exercise:
  ~ cequiv <{ while true do skip end }> <{ skip }>.
Proof.
  intros Hcequiv.
  unfold cequiv in Hcequiv.
  specialize (Hcequiv empty_st empty_st).
  destruct Hcequiv as [_ skip_to_loop].
  apply (while_true_nonterm <{true}> <{skip}> empty_st empty_st).
  - apply refl_bequiv.
  - apply skip_to_loop.
    apply E_Skip.
Qed.

(******************* Exercício Estendido: Imp Não Determinístico ********************)

(* Como vimos (no teorema ceval_deterministic do capítulo Imp), a relação de avaliação 
de Imp é determinística. No entanto, o não determinismo é uma parte importante da 
definição de muitas linguagens de programação reais. Por exemplo, em muitas linguagens 
imperativas (como C e suas variantes), a ordem em que os argumentos de uma função são 
avaliados não é especificada: o trecho de programa 

      x = 0;
      f(++x, x)

pode chamar f com os argumentos (1, 0) ou (1, 1), dependendo de como o compilador 
escolher ordenar as coisas. Isso pode ser um pouco confuso para os programadores, mas 
dá aos desenvolvedores de compiladores uma liberdade útil.

Neste exercício, vamos estender Imp com um comando não determinístico simples e 
estudar como essa mudança afeta a equivalência de programas. O novo comando tem a 
sintaxe HAVOC X, onde X é um identificador. O efeito de executar HAVOC X é atribuir 
um número arbitrário à variável X, de forma não determinística. Por exemplo, após 
executar o programa:

      HAVOC Y;
      Z := Y × 2

o valor de Y pode ser qualquer número, enquanto o valor de Z é o dobro do valor de Y 
(portanto, Z é sempre par). Observe que não estamos dizendo nada sobre as 
probabilidades dos resultados — apenas que existem (infinitamente) muitos resultados 
diferentes que podem possivelmente acontecer após a execução desse código não 
determinístico.

De certo modo, uma variável na qual executamos HAVOC corresponde aproximadamente a uma 
variável não inicializada em uma linguagem de baixo nível como C. Após o HAVOC, a 
variável armazena um número fixo, porém arbitrário. A maioria das fontes de não 
determinismo nas definições de linguagens existe justamente porque os programadores 
não se importam com qual escolha é feita (e, portanto, é bom deixar em aberto para 
que o compilador escolha a que for executar mais rápido).

Chamamos essa nova linguagem de Himp (''Imp estendida com HAVOC''). *)

Module Himp.

(* Para formalizar Himp, primeiro adicionamos uma cláusula à definição de comandos. *)

Inductive com : Type :=
  | CSkip : com
  | CAsgn : string -> aexp -> com
  | CSeq : com -> com -> com
  | CIf : bexp -> com -> com -> com
  | CWhile : bexp -> com -> com
  | CHavoc : string -> com. (* <--- NOVO *)

Notation "'havoc' l" := (CHavoc l)
                          (in custom com at level 60, l constr at level 0).
Notation "'skip'" := CSkip
  (in custom com at level 0) : com_scope.
Notation "x := y" := (CAsgn x y)
  (in custom com at level 0, x constr at level 0, y at level 85, no associativity,
    format "x := y") : com_scope.
Notation "x ; y" := (CSeq x y)
  (in custom com at level 90,
    right associativity,
    format "'[v' x ; '/' y ']'") : com_scope.
Notation "'if' x 'then' y 'else' z 'end'" := (CIf x y z)
  (in custom com at level 89, x at level 99, y at level 99, z at level 99,
    format "'[v' 'if' x 'then' '/ ' y '/' 'else' '/ ' z '/' 'end' ']'") : com_scope.
Notation "'while' x 'do' y 'end'" := (CWhile x y)
  (in custom com at level 89, x at level 99, y at level 99,
    format "'[v' 'while' x 'do' '/ ' y '/' 'end' ']'") : com_scope.

(* Exercício *)
(* Agora, precisamos estender a semântica operacional. Fornecemos abaixo um modelo 
para a relação ceval, especificando a semântica de passo grande (big-step semantics). 
Qual(is) regra(s) deve(m) ser adicionada(s) à definição de ceval para formalizar o 
comportamento do comando HAVOC? *)

Reserved Notation "st '=[' c ']=>' st'"
  (at level 40, c custom com at level 99, st constr, st' constr).

Inductive ceval : com -> state -> state -> Prop :=
  | E_Skip : forall st,
      st =[ skip ]=> st
  | E_Asgn : forall st a n x,
      aeval st a = n ->
      st =[ x := a ]=> (x !-> n ; st)
  | E_Seq : forall c1 c2 st st' st'',
      st =[ c1 ]=> st' ->
      st' =[ c2 ]=> st'' ->
      st =[ c1 ; c2 ]=> st''
  | E_IfTrue : forall st st' b c1 c2,
      beval st b = true ->
      st =[ c1 ]=> st' ->
      st =[ if b then c1 else c2 end ]=> st'
  | E_IfFalse : forall st st' b c1 c2,
      beval st b = false ->
      st =[ c2 ]=> st' ->
      st =[ if b then c1 else c2 end ]=> st'
  | E_WhileFalse : forall b st c,
      beval st b = false ->
      st =[ while b do c end ]=> st
  | E_WhileTrue : forall st st' st'' b c,
      beval st b = true ->
      st =[ c ]=> st' ->
      st' =[ while b do c end ]=> st'' ->
      st =[ while b do c end ]=> st''
  | E_Havoc : forall st x n,
      st =[ havoc x ]=> (x !-> n; st)

  where "st '=[' c ']=>' st'" := (ceval c st st').

(* Como verificação de sanidade (sanity check), as seguintes afirmações devem ser 
demonstráveis para a sua definição: *)

Example havoc_example1 : empty_st =[ havoc X ]=> (X !-> 0).
Proof.
  apply E_Havoc.
Qed.

Example havoc_example2 :
  empty_st =[ skip; havoc Z ]=> (Z !-> 42).
Proof.
 apply E_Seq with empty_st;
 constructor.
Qed.

(* Por fim, repetimos a definição de equivalência de comandos vista anteriormente: *)

Definition cequiv (c1 c2 : com) : Prop := forall st st' : state,
  st =[ c1 ]=> st' <-> st =[ c2 ]=> st'.

(* Vamos aplicar essa definição para provar que alguns programas não determinísticos 
são equivalentes / não equivalentes. *)

(* Exercício *)
(* Os dois programas a seguir são equivalentes? *)

Definition pXY :=
  <{ havoc X ; havoc Y }>.

Definition pYX :=
  <{ havoc Y; havoc X }>.

(* Se você acha que eles são equivalentes, prove isso. Se você acha que não são, prove 
isso [também]. *)

Theorem pXY_cequiv_pYX :
  cequiv pXY pYX \/ ~ cequiv pXY pYX.
Proof.
  (* Dica: Você pode querer usar t_update_permute em algum momento,
     caso em que provavelmente restará X ≠ Y como hipótese.
     Você pode usar discriminate para descartar isso. *)
  left.
  unfold cequiv.
  unfold pXY, pYX.
  intros st st'.
  split.
  - (* -> *)
    intros Hxy.
    inversion Hxy; subst.
    inversion H1; subst.
    inversion H4; subst.
    rewrite t_update_permute.
    + apply E_Seq with (Y !-> n0; st); 
      apply E_Havoc.
    + intros Heq.
      discriminate Heq.
  - (* <- *)
    intros Hyx.
    inversion Hyx; subst.
    inversion H1; subst.
    inversion H4; subst.
    rewrite t_update_permute.
    + apply E_Seq with (X !-> n0; st);
      apply E_Havoc.
    + intros Heq. 
      discriminate Heq.
Qed.

(* Exercício *)
(* Os dois programas a seguir são equivalentes? *)

Definition ptwice :=
  <{ havoc X; havoc Y }>.

Definition pcopy :=
  <{ havoc X; Y := X }>.

(* Se você acha que eles são equivalentes, então prove isso. Se você acha que não são, 
então prove isso [também]. (Dica: Você pode achar a tática assert útil.) *)

Theorem ptwice_cequiv_pcopy :
  cequiv ptwice pcopy \/ ~ cequiv ptwice pcopy.
Proof.
  right.
  unfold cequiv, ptwice, pcopy.
  intros Hcequiv.
  destruct (Hcequiv empty_st (Y !-> 1; X !-> 0; empty_st)) as [H1 _].
  assert (Hp : empty_st =[ havoc X; havoc Y ]=>
                 (Y !-> 1; X !-> 0; empty_st)).
  { apply E_Seq with (X !-> 0; empty_st); apply E_Havoc. }
  apply H1 in Hp.
  inversion Hp; subst.
  inversion H2; subst.
  inversion H5; subst.
   assert (HY : (Y !-> aeval (X !-> n) X; X !-> n) Y = (Y !-> 1; X !-> 0) Y)
    by (rewrite H6; reflexivity).
  assert (HX : (Y !-> aeval (X !-> n) X; X !-> n) X = (Y !-> 1; X !-> 0) X)
    by (rewrite H6; reflexivity).
  unfold t_update in HY. simpl in HY.
  unfold t_update in HX. simpl in HX.
  rewrite HY in HX. discriminate HX.
Qed.

(* A definição de equivalência de programas que estamos usando aqui tem algumas 
consequências sutis para programas que podem entrar em loop infinito. O que o cequiv 
diz é que o conjunto de possíveis resultados terminantes de dois programas equivalentes 
é o mesmo. No entanto, em uma linguagem com não determinismo, como o Himp, alguns 
programas sempre terminam, alguns sempre divergem e outros podem terminar de forma não 
determinística em algumas execuções e divergir em outras. A parte final do exercício 
a seguir ilustra esse fenômeno. *)

(* Exercício *)
(* Considere os comandos a seguir: *)

Definition p1 : com :=
  <{ while ~ (X = 0) do
       havoc Y;
       X := X + 1
     end }>.

Definition p2 : com :=
  <{ while ~ (X = 0) do
       skip
     end }>.

(* Intuitivamente, p1 e p2 têm o mesmo comportamento de terminação: ou entram em loop 
infinito, ou terminam no mesmo estado em que começaram. Podemos capturar o 
comportamento de terminação de p1 e p2 individualmente com estes lemas: *)

Lemma p1_may_diverge : forall st st', st X <> 0 ->
  ~ st =[ p1 ]=> st'.
Proof.
  intros st st' Hneq Hst.
  unfold p1 in Hst.
  remember <{ while ~ X = 0 do havoc Y; X := X + 1 end }> 
  as c eqn:Hc. 
  induction Hst; try discriminate Hc. (* Descarta os outros construtores *)
  - (* E_WhileFalse *)
    inversion Hc; subst.
    simpl in H.
    apply negb_false_iff in H.
    apply eqb_eq in H.
    rewrite H in Hneq.
    apply Hneq; reflexivity.
  - (* E_WhileTrue *)
    apply IHHst2.
    inversion Hc; subst.
    inversion Hst1; subst.
    inversion H5; subst.
    + intros Contra.
      simpl in Contra.
      rewrite t_update_eq in Contra.
      lia.
    + assumption.
Qed.

Lemma p2_may_diverge : forall st st', st X <> 0 ->
  ~ st =[ p2 ]=> st'.
Proof.
  intros st st' Hneq Hst.
  unfold p2 in Hst.
   remember <{ while ~ X = 0 do skip end }> as c eqn:Hc.
   induction Hst; try discriminate Hc.
   - (* E_WhileFalse *) 
      inversion Hc; subst.
      simpl in H. apply negb_false_iff in H.
      apply eqb_eq in H. 
      rewrite H in Hneq. apply Hneq;
      reflexivity.
  - (* E_WhileTrue *)
    apply IHHst2.
    + inversion Hc; subst.
      inversion Hst1; subst.
      assumption.
    + assumption.
Qed.

(* Use esses dois lemas para provar que p1 e p2 são, na verdade, equivalentes. *)

Theorem p1_p2_equiv : cequiv p1 p2.
Proof.
  unfold cequiv.
  intros st st'.
  destruct (st X =? 0) eqn:Heq.
  - (* (st X =? 0) = true *)
    split.
    + (* -> *)
      intros Hp1.
      unfold p1, p2 in *.
      apply eqb_eq in Heq.
      inversion Hp1; subst.
      * (* E_WhileFalse *)
        apply E_WhileFalse.
        assumption.
      * (* E_WhileTrue *)
        simpl in H1.
        rewrite Heq in H1.
        discriminate H1.
    + (* <- *)
      intros Hp2.
      unfold p1, p2 in *.
      apply eqb_eq in Heq.
      inversion Hp2; subst.
      * (* E_WhileFalse *)
        apply E_WhileFalse.
        assumption.
      * (* E_WhileTrue *)
        simpl in H1.
        rewrite Heq in H1.
        discriminate H1.
  - (* (st X =? 0) = false *)
    split.
    + (* -> *)
      intros Hp1.
      apply eqb_neq in Heq.
      exfalso.
      apply (p1_may_diverge st st' Heq).
      assumption.
    + (* <- *)
      intros Hp2.
      apply eqb_neq in Heq.
      exfalso.
      apply (p2_may_diverge st st' Heq).
      assumption.
Qed.

(* Prove que os programas a seguir não são equivalentes. (Dica: Qual deve ser o valor 
de Z quando p3 termina? E quanto a p4?) *)

Definition p3 : com :=
  <{ Z := 1;
     while X <> 0 do
       havoc X;
       havoc Z
     end }>.

Definition p4 : com :=
  <{ X := 0;
     Z := 1 }>.

Theorem p3_p4_inequiv : ~ cequiv p3 p4.
Proof.
  intros Hcequiv.
  unfold cequiv, p3, p4 in Hcequiv.
  destruct (Hcequiv (X !-> 1) (Z !-> 2; X !-> 0; Z !-> 1; X !-> 1)) as [H1 _].
  assert (Hp3 : (X !-> 1) =[
    Z := 1;
    while X <> 0 do havoc X; havoc Z end
  ]=> (Z !-> 2; X !-> 0; Z !-> 1; X !-> 1)).
  {
    apply E_Seq with (Z !-> 1; X !-> 1).
    - apply E_Asgn. reflexivity.
    - apply E_WhileTrue with (Z !-> 2; X !-> 0; Z !-> 1; X !-> 1).
      + reflexivity.
      + apply E_Seq with (X !-> 0; Z !-> 1; X !-> 1).
        * apply E_Havoc.
        * apply E_Havoc.
      + apply E_WhileFalse. reflexivity.
  }
  apply H1 in Hp3.
  inversion Hp3; subst.
  inversion H5; subst.
  inversion H6; subst.
  assert (Hz1 : (Z !-> 1; st') Z = 1).
  { rewrite t_update_eq. reflexivity. }
  assert (Hz2 : (Z !-> 2; X !-> 0; Z !-> 1; X !-> 1) Z = 2).
  { rewrite t_update_eq. reflexivity. }
  assert (Hcontra : 1 = 2).
  {
    rewrite <- H0 in Hz2.
    rewrite Hz1 in Hz2.
    discriminate Hz2.
  }
  discriminate Hcontra.
Qed.          

(* Prove que os seguintes comandos são equivalentes. (Dica: como mencionado acima, 
nossa definição de cequiv para Himp leva em conta apenas os conjuntos de possíveis 
configurações terminais: dois programas são equivalentes se, e somente se, o conjunto 
de possíveis estados terminais for o mesmo para ambos os programas quando dado um 
mesmo estado inicial st. Se p5 terminar, qual deve ser o estado final? Por outro lado, 
é sempre possível fazer p5 terminar?) *)

Definition p5 : com :=
  <{ while X <> 1 do
       havoc X
     end }>.

Definition p6 : com :=
  <{ X := 1 }>.

(* Lema auxiliar *)
Lemma update_same_val : forall (st : state) x v,
  st x = v -> (x !-> v; st) = st.
Proof.
  intros st x v H. subst. apply t_update_same.
Qed.

Theorem p5_p6_equiv : cequiv p5 p6.
Proof.
  unfold cequiv, p5, p6.
  intros st st'.
  split.
  - (* -> *)
    intros Hp5.
    remember <{ while X <> 1 do havoc X end }> as c eqn:Hc.
    induction Hp5 as
      [ st                                         (* E_Skip *)
      | st a n x Ha                                (* E_Asgn *)
      | c1 c2 st st1 st2 H1 IH1 H2 IH2             (* E_Seq *)
      | st st1 b c1 c2 Hb H1 IH1                   (* E_IfTrue *)
      | st st1 b c1 c2 Hb H1 IH1                   (* E_IfFalse *)
      | b st c Hb                                  (* E_WhileFalse *)
      | st st1 st2 b c Hb H1 IH1 H2 IH2            (* E_WhileTrue *)
      | st x n                                     (* E_Havoc *)
      ]; try discriminate.
    + (* E_WhileFalse: o loop não entrou, st X = 1 *)
      inversion Hc; subst.
      simpl in Hb.
      apply negb_false_iff in Hb.
      apply eqb_eq in Hb.
      assert (Hasgn : st =[ X := 1 ]=> (X !-> 1; st))
        by (apply E_Asgn; reflexivity).
      rewrite (update_same_val st X 1 Hb) in Hasgn.
      exact Hasgn.
    + (* E_WhileTrue: uma volta (havoc X) e o resto do loop *)
      specialize (IH2 Hc).
      inversion Hc; subst.
      inversion H1; subst.
      inversion IH2; subst.
      rewrite t_update_shadow.
      apply E_Asgn.
      reflexivity.
  - (* <- *)
    intros Hp6.
    inversion Hp6; subst.
    simpl.
    destruct (st X =? 1) eqn:E.
    + (* X já vale 1: o loop não entra *)
      assert (Hx : st X = 1) by (apply eqb_eq; exact E).
      rewrite (update_same_val st X 1 Hx).
      apply E_WhileFalse.
      simpl. rewrite E. reflexivity.
    + (* X <> 1: entra no loop, o havoc escolhe 1, e o loop sai *)
      apply E_WhileTrue with (X !-> 1; st).
      * simpl. rewrite E. reflexivity.
      * apply E_Havoc.
      * apply E_WhileFalse. reflexivity.
Qed.

End Himp.

(******************************** Exercícios Adicionais ****************************)

(* Exercício *)
(* (Dica: você pode ou não — dependendo de como abordar o problema — precisar usar 
functional_extensionality explicitamente neste exercício.) *)

Theorem swap_noninterfering_assignments: forall l1 l2 a1 a2,
  l1 <> l2 ->
  var_not_used_in_aexp l1 a2 ->
  var_not_used_in_aexp l2 a1 ->
  cequiv
    <{ l1 := a1; l2 := a2 }>
    <{ l2 := a2; l1 := a1 }>.
Proof.
  intros l1 l2 a1 a2 Hneq Hvnul1a2 Hvnul2a1.
  unfold cequiv. intros st st'. split.
- (* -> *)
    intros H12.
    inversion H12; subst. inversion H4; subst. inversion H1; subst.
    apply E_Seq with (st' := (l2 !-> aeval st a2; st)).
    + apply E_Asgn. reflexivity. (* l2 := a2 *)
    + rewrite t_update_permute.
      * rewrite (aeval_weakening l1 _ a2 _ Hvnul1a2). (* a2 livre de l1 *)
        apply (E_Asgn _ _ (aeval st a1)).
        rewrite (aeval_weakening l2 _ a1 _ Hvnul2a1). reflexivity. (* a1 livre de l2 *)
      * intro Heq. apply Hneq. exact Heq.
- (* <- *)
    intros H21.
    inversion H21; subst. inversion H4; subst. inversion H1; subst.
    apply E_Seq with (st' := (l1 !-> aeval st a1; st)).
    + apply E_Asgn. reflexivity. (* l1 := a1 *)
    + rewrite t_update_permute.
      * rewrite (aeval_weakening l2 _ a1 _ Hvnul2a1). (* a1 livre de l2 *)
        apply (E_Asgn _ _ (aeval st a2)).
        rewrite (aeval_weakening l1 _ a2 _ Hvnul1a2). reflexivity. (* a2 livre de l1 *)
      * intro Heq. apply Hneq. symmetry. exact Heq.
Qed.

(* Este exercício estende o exercício opcional add_for_loop do capítulo Imp, no qual 
você foi solicitado a estender a linguagem de comandos com laços for no estilo da 
linguagem C. Prove que o comando: 

      for (c1; b; c2) {
          c3
      }

é equivalente a:

       c1;
       while b do
         c3;
         c2
       end *)

Module For.

Inductive com : Type :=
  | CSkip : com
  | CAsgn : string -> aexp -> com
  | CSeq : com -> com -> com
  | CIf : bexp -> com -> com -> com
  | CWhile : bexp -> com -> com
  | CHavoc : string -> com
  | CFor : com -> bexp -> com -> com -> com.   (* init, test, update, body *)

Notation "'havoc' l" := (CHavoc l)
                          (in custom com at level 60, l constr at level 0).
Notation "'skip'" := CSkip
  (in custom com at level 0) : com_scope.
Notation "x := y" := (CAsgn x y)
  (in custom com at level 0, x constr at level 0, y at level 85, no associativity,
    format "x := y") : com_scope.
Notation "x ; y" := (CSeq x y)
  (in custom com at level 90,
    right associativity,
    format "'[v' x ; '/' y ']'") : com_scope.
Notation "'if' x 'then' y 'else' z 'end'" := (CIf x y z)
  (in custom com at level 89, x at level 99, y at level 99, z at level 99,
    format "'[v' 'if' x 'then' '/ ' y '/' 'else' '/ ' z '/' 'end' ']'") : com_scope.
Notation "'while' x 'do' y 'end'" := (CWhile x y)
  (in custom com at level 89, x at level 99, y at level 99,
    format "'[v' 'while' x 'do' '/ ' y '/' 'end' ']'") : com_scope.

Reserved Notation "st '=[' c ']=>' st'"
  (at level 40, c custom com at level 99, st constr, st' constr).
Notation "'for' '(' i ',' t ',' u ')' 'do' b 'end'" := (CFor i t u b)
  (in custom com at level 89,
   i at level 99, t at level 99, u at level 99, b at level 99) : com_scope.

Inductive ceval : com -> state -> state -> Prop :=
  | E_Skip : forall st,
      st =[ skip ]=> st
  | E_Asgn : forall st a n x,
      aeval st a = n ->
      st =[ x := a ]=> (x !-> n ; st)
  | E_Seq : forall c1 c2 st st' st'',
      st =[ c1 ]=> st' ->
      st' =[ c2 ]=> st'' ->
      st =[ c1 ; c2 ]=> st''
  | E_IfTrue : forall st st' b c1 c2,
      beval st b = true ->
      st =[ c1 ]=> st' ->
      st =[ if b then c1 else c2 end ]=> st'
  | E_IfFalse : forall st st' b c1 c2,
      beval st b = false ->
      st =[ c2 ]=> st' ->
      st =[ if b then c1 else c2 end ]=> st'
  | E_WhileFalse : forall b st c,
      beval st b = false ->
      st =[ while b do c end ]=> st
  | E_WhileTrue : forall st st' st'' b c,
      beval st b = true ->
      st =[ c ]=> st' ->
      st' =[ while b do c end ]=> st'' ->
      st =[ while b do c end ]=> st''
  | E_Havoc : forall st x n,
      st =[ havoc x ]=> (x !-> n; st)
  | E_ForFalse : forall init test update body st st1,
      st =[ init ]=> st1 ->
      beval st1 test = false ->
      st =[ for (init, test, update) do body end ]=> st1
  | E_ForTrue : forall init test update body st st1 st2 st3 st4,
      st =[ init ]=> st1 ->
      beval st1 test = true ->
      st1 =[ body ]=> st2 ->
      st2 =[ update ]=> st3 ->
      st3 =[ for (skip, test, update) do body end ]=> st4 ->
      st =[ for (init, test, update) do body end ]=> st4
  
where "st '=[' c ']=>' st'" := (ceval c st st').

Definition cequiv (c1 c2 : com) : Prop :=
  forall st st' : state,
    (st =[ c1 ]=> st') <-> (st =[ c2 ]=> st').

(* Lema auxiliar: sem inicialização (init = skip), o for equivale ao while 
   correspondente. *)
Lemma for_skip_while : forall test update body st st',
  st =[ for (skip, test, update) do body end ]=> st' <->
  st =[ while test do body ; update end ]=> st'.
Proof.
  intros t u b st st'.
  split.
  - (* -> *)
    intros Hfor.
    remember <{ for (skip, t, u) do b end }> as c eqn:Hc.
    induction Hfor; try discriminate.
    + inversion Hc; subst.
      inversion Hfor; subst.
      apply (E_WhileFalse _ _ _ H).
    + inversion Hc; subst.
      inversion Hfor1; subst.
      apply E_WhileTrue with st3.
      * assumption.
      * apply E_Seq with st2; assumption.
      * apply IHHfor4. assumption.
  - (* <- *)  
    intros Hwhile.
    remember  <{while t do b; u end }> as c0 eqn: Heqc.
    induction Hwhile; try discriminate.
    + apply E_ForFalse.
      * apply E_Skip.
      * inversion Heqc; subst. assumption.
    + inversion Hwhile1; subst; try discriminate.
      apply E_ForTrue with st st'0 st'.
        * apply E_Skip.
        * inversion Heqc; subst. assumption.
        * inversion Heqc; subst. assumption.
        * inversion Heqc; subst. assumption.
        * apply IHHwhile2. assumption.
Qed.

Theorem for_while_equiv : forall init test update body,
  cequiv
    <{ for (init, test, update) do body end }>
    <{ init ; while test do body ; update end }>.
Proof.
  intros i t u b.
  unfold cequiv.
  intros st st'.
  split.
  - (* -> *)
    intros Hfor.
    inversion Hfor; subst.
    + apply E_Seq with st'.
      -- assumption.
      -- apply E_WhileFalse. assumption.
    + apply E_Seq with st1.
      -- assumption.
      -- apply for_skip_while.
         apply E_ForTrue with st1 st2 st3.
         --- apply E_Skip.
         --- assumption.
         --- assumption.
         --- assumption.
         --- assumption.
  - (* <- *)
    intros Hseq.
    inversion Hseq; subst.
    apply for_skip_while in H4.
    inversion H4; subst.
    + apply E_ForFalse.
      -- inversion H7; subst.
         assumption.
      -- assumption.
    + inversion H5; subst.
      apply E_ForTrue with st1 st2 st3.
      -- assumption.
      -- assumption.
      -- assumption.
      -- assumption.
      -- assumption.
Qed.

End For.

(* Exercício *)
(* Neste exercício, definimos uma variante assimétrica da equivalência de programas 
que chamamos de aproximação de programas (program approximation). Dizemos que um 
programa c1 aproxima um programa c2 quando, para cada um dos estados iniciais para os 
quais c1 termina, c2 também termina e produz o mesmo estado final. Formalmente, a 
aproximação de programas é definida da seguinte maneira: *)

Definition capprox (c1 c2 : com) : Prop := forall (st st' : state),
  st =[ c1 ]=> st' -> st =[ c2 ]=> st'.

(* Por exemplo, o programa

  c1 = while X ≠ 1 do
         X := X - 1
       end

aproxima c2 = X := 1, mas c2 não aproxima c1, já que c1 não termina quando X = 0, ao 
passo que c2 termina. Se dois programas aproximam um ao outro em ambas as direções,
então eles são equivalentes.

Encontre dois programas c3 e c4 tais que nenhum dos dois aproxime o outro. *)

Definition c3 : com :=
  <{while X <> 1 do
    X := X - 1
    end}>.

Definition c4 : com :=
  <{while X <> 0 do
    X := X + 1
    end}>.

Lemma c3_may_diverge : forall st st', st X = 0 ->
  ~ st =[ c3 ]=> st'.
Proof.
  intros st st' Hx0 Hst.
  unfold c3 in Hst.
  remember <{ while X <> 1 do X := X - 1 end  }> 
  as c eqn:Hc. 
  induction Hst; try discriminate Hc. (* Descarta os outros construtores *)
  - (* E_WhileFalse *)
    inversion Hc; subst.
    simpl in H.
    apply negb_false_iff in H.
    apply eqb_eq in H.
    rewrite H in Hx0.
    discriminate Hx0.
  - (* E_WhileTrue *)
    apply IHHst2.
    + inversion Hc; subst.
       inversion Hst1; subst.
       simpl.
       rewrite t_update_eq.
       rewrite Hx0.
       reflexivity.
    + assumption.
Qed.

Lemma c4_may_diverge : forall st st', st X <> 0 ->
  ~ st =[ c4 ]=> st'.
Proof.
  intros st st' Hneq Hst.
  unfold c4 in Hst.
  remember <{ while X <> 0 do X := X + 1 end }> 
  as c eqn:Hc. 
  induction Hst; try discriminate Hc. (* Descarta os outros construtores *)
  - (* E_WhileFalse *)
    inversion Hc; subst.
    simpl in H.
    apply negb_false_iff in H.
    apply eqb_eq in H.
    rewrite H in Hneq.
    apply Hneq. reflexivity.
  - (* E_WhileTrue *)
    apply IHHst2.
    + inversion Hc; subst.
       inversion Hst1; subst.
       rewrite t_update_eq.
       simpl.
       lia.
    + assumption.
Qed.

Theorem c3_c4_different : ~ capprox c3 c4 /\ ~ capprox c4 c3.
Proof.
  split.
  - (* -> *)
  intros Hc3c4.
  assert (Hc3 : (X !-> 1) =[ c3 ]=> (X !-> 1)). {
    unfold c3.
    apply E_WhileFalse.
    reflexivity.
  }
  apply Hc3c4 in Hc3.
  apply (c4_may_diverge (X !-> 1) (X !-> 1)).
    + intros contra.
      discriminate contra.
    + assumption.
  - (* <- *)
    intros Hc4c3.
    assert (Hc4 : (X !-> 0) =[ c4 ]=> (X !-> 0)). {
      unfold c4.
      apply E_WhileFalse.
      reflexivity.
      }
    apply Hc4c3 in Hc4.
    apply (c3_may_diverge (X !-> 0) (X !-> 0)).
    + reflexivity.
    + assumption.
Qed.

(* Encontre um programa cmin que aproxime todos os outros programas. *)

Definition cmin : com :=
  <{ while true do skip end }>.

Theorem cmin_minimal : forall c, capprox cmin c.
Proof.
  intros c.
  unfold capprox, cmin.
  intros st st' Hw.
  exfalso.
  apply (while_true_nonterm <{ true }> <{ skip }> st st').
  - apply refl_bequiv.
  - exact Hw.
Qed.

(* Por fim, encontre uma propriedade não trivial que seja preservada pela aproximação 
de programas (ao ir da esquerda para a direita). *)

Definition zprop (c : com) : Prop :=
  exists st st', st =[ c ]=> st'.

Theorem zprop_preserving : forall c c',
  zprop c -> capprox c c' -> zprop c'.
Proof.
  unfold zprop, capprox.
  intros c c' [st [st' Hc]] Happrox.
  exists st, st'.
  apply Happrox.
  exact Hc.
Qed.