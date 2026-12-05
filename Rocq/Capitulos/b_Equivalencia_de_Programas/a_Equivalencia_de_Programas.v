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

     