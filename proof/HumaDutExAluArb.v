From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutExMul HumaDutExMulMask HumaDutExMulWinner.
Module ExAluArb.
Import ExMulMask.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation R := (rd d st).
Local Notation B := (PhysicalGuard.read d st).
Local Notation G := (Select.good d st 193).
Ltac step :=
  intros; unfold ev,RV.resize,RV.cast in *; cbn [evalExpr] in *;
  repeat match goal with
  | K : evalExpr _ _ _ _ _ _ = _ |- _ => progress rewrite K
  end; reflexivity.
Lemma grant v busy inv plus k any :
  atwidth v 1 -> atwidth busy 1 ->
  ExMul.network 2 (join 2 1 (op v) (op busy)) inv plus k ->
  drives any 1 (VExprUniOp VUniOr (join 2 1 (op v) (op busy))) ->
  flag st (id v)=true -> flag st (id busy)=false ->
  R (id k)=value 2 2 /\ B (id any) true.
Proof.
  intros X Y T D A C.
  pose proof (tap_bit _ _ H _ _ _ X) as V. rewrite A in V.
  pose proof (tap_bit _ _ H _ _ _ Y) as W. rewrite C in W.
  pose proof (join_value d st 1 1 (op v) (op busy) 1 0 ltac:(lia) ltac:(lia) V W) as Q.
  change (ev d st (join 2 1 (op v) (op busy))=value 2 2) in Q.
  split.
  - exact (ExMul.priority d st H _ _ _ _ _ _ 1 2 _ T Q ltac:(step) ltac:(step) ltac:(step)).
  - apply (Frame.compute _ _ H _ _ _ _ _ _ D).
    unfold ev,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st). rewrite Q. reflexivity.
Qed.
Lemma grant0 : flag st 52753=true -> flag st 56672=false ->
  R 53194=value 3 2 /\ B 53196 true /\ flag st 53436=false.
Proof.
  intros A C. pose proof (tap_bit _ _ H 52753 296 93 ltac:(vm_compute;auto)) as V. rewrite A in V.
  pose proof (tap_bit _ _ H 56672 339 143 ltac:(vm_compute;auto)) as W. rewrite C in W.
  pose proof (tap_bit _ _ H 52768 296 94 ltac:(vm_compute;auto)) as Y.
  pose proof (join_value d st 1 1 (node 52753) (node 56672) 1 0 ltac:(lia) ltac:(lia) V W) as Q.
  pose proof (join_value d st 1 2 (node 52768) _ (Z.b2z (flag st 52768)) _
     ltac:(lia) ltac:(lia) Y Q) as X.
  assert (T:ExMul.network 3 (join 3 2 (node 52768) (join 2 1 (node 52753) (node 56672)))
    (L 53192 343 1) (L 53193 346 41) (L 53194 348 221)) by (vm_compute;repeat constructor).
  assert (P:R 53194=value 3 2).
  { destruct (flag st 52768).
    - exact (ExMul.priority d st H _ _ _ _ _ _ 1 2 _ T X ltac:(step) ltac:(step) ltac:(step)).
    - exact (ExMul.priority d st H _ _ _ _ _ _ 5 6 _ T X ltac:(step) ltac:(step) ltac:(step)). }
  split;[exact P|]. split.
  - apply (Frame.compute _ _ H 53196 1 343 2
      (VExprUniOp VUniOr (join 3 2 (node 52768) (join 2 1 (node 52753) (node 56672)))) 1
      ltac:(vm_compute;reflexivity)).
    unfold ev,node,join,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in V,W,Y.
    rewrite V,W,Y. destruct (flag st 52768);reflexivity.
  - assert (N:B 53202 false).
    { apply (Frame.compute _ _ H 53202 1 352 180
        (VExprUniOp VUniOr (join 3 2 (VExprPriSelectConstRange (node 53194)
           (RV.num 2) (RV.num 2)) (RV.lit 2 0))) 0 ltac:(vm_compute;reflexivity)).
      unfold ev,node,join,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in P. rewrite P. reflexivity. }
    rewrite (ArbInteger.exact_select d st H 53436).
    change (flag st 53202 && flag st 53424 = false).
    now rewrite (ReadRoute.bit_value _ _ _ _ N).
Qed.
Lemma join_second k a b y :
  drives k 193 (VExprBinOp VBinBOr (op a) (op b)) ->
  G (op a) 0 -> G (op b) y -> G (op k) y.
Proof.
  intros T [_ P] [X Q]. split;[exact X|].
  apply (Frame.compute _ _ H _ _ _ _ _ _ T). apply Pack.resize_same;[lia|exact X|].
  unfold ev. cbn [evalExpr]. fold (ev d st). rewrite P,Q.
  change (value 193 (Z.lor 0 ((y mod 2^193) mod 2^193)) = value 193 y).
  rewrite Z.lor_0_l,Z.mod_mod,(Z.mod_small _ _ X) by lia. reflexivity.
Qed.
Lemma winner sel w k a b x y :
  w=2 \/ w=3 ->
  stage 193 mask193 a x (gate sel 0) -> stage 193 mask193 b y (gate sel 1) ->
  drives k 193 (VExprBinOp VBinBOr (op a) (op b)) ->
  R sel = value w 2 -> G (op k) (data st y).
Proof.
  intros W X Y T P. unfold rd in P.
  assert (A:ev d st (gate sel 0)=value 1 0 /\ ev d st (gate sel 1)=value 1 1).
  { unfold ev,gate,node. cbn [evalExpr]. rewrite P. destruct W as [->| ->];split;reflexivity. }
  exact (join_second _ _ _ _ T
    (masked _ _ H 193 _ _ _ _ false ltac:(lia) (expand193 d st) X (proj1 A))
    (masked _ _ H 193 _ _ _ _ true ltac:(lia) (expand193 d st) Y (proj2 A))).
Qed.
End Run.
End ExAluArb.
