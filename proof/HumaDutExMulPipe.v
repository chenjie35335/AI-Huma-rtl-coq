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
From Huma Require Import HumaDutExMul HumaDutExMulMask HumaDutExMulWinner HumaDutExMulResult HumaDutStatusBits.
Module ExMulPipe.
Import ExMul ExMulMask ExMulWinner ExMulResult StatusBits.
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Local Notation R := (rd d st).
Local Notation G := (Select.good d st).
Ltac arithmetic_step :=
  intros; unfold ev,RV.resize,RV.cast in *; cbn [evalExpr] in *;
  repeat match goal with
  | K : evalExpr _ _ _ _ _ _ = _ |- _ => progress rewrite K
  end; reflexivity.
Lemma second a b i j k any ready done_ :
  network 2 (join 2 1 (op a) (op b)) i j k ->
  drives any 1 (VExprUniOp VUniOr (join 2 1 (op a) (op b))) ->
  drives done_ 1 (la (op any) (op ready)) ->
  atwidth a 1 -> atwidth b 1 -> atwidth ready 1 ->
  flag st (id done_) = true -> flag st (id b) = false ->
  R (id k) = value 2 2.
Proof.
  intros T A D W V Q M N.
  pose proof (tap_bit _ _ H _ _ _ W) as X. pose proof (tap_bit _ _ H _ _ _ V) as Y.
  rewrite N in Y.
  pose proof (join_value d st 1 1 (op a) (op b) (Z.b2z (flag st (id a))) 0
      ltac:(lia) ltac:(lia) X Y) as Z.
  destruct (flag st (id a)).
  - exact (priority d st H _ _ _ _ _ _ 1 2 _ T Z
       ltac:(arithmetic_step) ltac:(arithmetic_step) ltac:(arithmetic_step)).
  - assert (P:B (id any) false).
    { apply (Frame.compute _ _ H _ _ _ _ _ _ A).
      change (ev d st (join 2 1 (op a) (op b)) = value 2 0) in Z. unfold ev,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st). rewrite Z. reflexivity. }
    pose proof (logical d st H _ _ _ false _ D P (tap_bit _ _ H _ _ _ Q)) as F.
    pose proof (ReadRoute.bit_value d st _ false F) as L. congruence.
Qed.
Lemma combine l a b x : drives l 79 (VExprBinOp VBinBOr (op a) (op b)) ->
  G 79 (op a) 0 -> G 79 (op b) x -> G 79 (op l) x.
Proof.
  intros T [_ P] [X Q]. split;[exact X|].
  apply (Frame.compute _ _ H _ _ _ _ _ _ T). apply Pack.resize_same;[lia|exact X|].
  unfold ev. cbn [evalExpr]. fold (ev d st). rewrite P,Q.
  change (value 79 (Z.lor 0 ((x mod 2^79) mod 2^79)) = value 79 x).
  rewrite Z.lor_0_l,Z.mod_mod,(Z.mod_small _ _ X) by lia. reflexivity.
Qed.
Lemma younger0 : flag st 56672 = true -> flag st 56645 = false ->
  word st 56669 = data st packet56668.
Proof.
  intros M N.
  assert (P:R 56665 = value 2 2).
  { exact (second (L 56657 309 9) (L 56645 309 8) (L 56662 315 295) (L 56664 322 693) (L 56665 325 112)
      (L 56666 315 296) (L 56671 333 391) (L 56672 339 143)
      ltac:(vm_compute;repeat constructor) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) M N). }
  unfold rd in P.
  assert (S0:ev d st (gate 56665 0) = value 1 (Z.b2z false)).
  { unfold ev,gate,node. cbn [evalExpr]. rewrite P. reflexivity. }
  assert (S1:ev d st (gate 56665 1) = value 1 (Z.b2z true)).
  { unfold ev,gate,node. cbn [evalExpr]. rewrite P. reflexivity. }
  pose proof (masked _ _ H 79 _ _ _ _ _ ltac:(lia) (expand79 d st) row56667 S0) as A.
  pose proof (masked _ _ H 79 _ _ _ _ _ ltac:(lia) (expand79 d st) row56668 S1) as B1.
  pose proof (combine (L 56669 333 390) (L 56667 329 380) (L 56668 329 381) _
      ltac:(vm_compute;reflexivity) A B1) as J.
  exact (read_word _ _ H (L 56669 333 390) 79 _ ltac:(vm_compute;auto) J).
Qed.
Theorem port0 : flag st 56672 = true ->
  routed st 53201 53437 (if flag st 56645 then word st 236937 else word st 236942)
    (if flag st 56645 then word st 236936 else word st 236941).
Proof.
  intro M. pose proof (route0 _ _ H M) as Y. destruct (flag st 56645) eqn:U.
  - rewrite (winner56669 _ _ H U) in Y.
    pose proof (entry (word st 236937) (word st 236936) (word st 236938) (word st 236935) (word st 56650)
      (proj1 (PhysicalPc.get _ _ H 236937 32 849 965 ltac:(vm_compute;auto)))
      (proj1 (PhysicalPc.get _ _ H 236936 7 849 964 ltac:(vm_compute;auto)))) as [F J].
    split;[rewrite <- F;exact (proj1 Y)|rewrite <- J;exact (proj2 Y)].
  - rewrite (younger0 M U) in Y.
    pose proof (entry (word st 236942) (word st 236941) (word st 236943) (word st 236940) (word st 56661)
      (proj1 (PhysicalPc.get _ _ H 236942 32 849 970 ltac:(vm_compute;auto)))
      (proj1 (PhysicalPc.get _ _ H 236941 7 849 969 ltac:(vm_compute;auto)))) as [F J].
    split;[rewrite <- F;exact (proj1 Y)|rewrite <- J;exact (proj2 Y)].
Qed.
Lemma younger2 : flag st 56756 = true -> flag st 56729 = false ->
  word st 56752 = data st packet56751.
Proof.
  intros M N.
  assert (P:R 56748 = value 2 2).
  { exact (second (L 56741 309 11) (L 56729 309 10) (L 56746 315 298) (L 56747 322 695) (L 56748 325 114)
      (L 56749 315 299) (L 56755 333 393) (L 56756 339 154)
      ltac:(vm_compute;repeat constructor) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
      ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) M N). }
  unfold rd in P.
  assert (S0:ev d st (gate 56748 0) = value 1 (Z.b2z false)).
  { unfold ev,gate,node. cbn [evalExpr]. rewrite P. reflexivity. }
  assert (S1:ev d st (gate 56748 1) = value 1 (Z.b2z true)).
  { unfold ev,gate,node. cbn [evalExpr]. rewrite P. reflexivity. }
  pose proof (masked _ _ H 79 _ _ _ _ _ ltac:(lia) (expand79 d st) row56750 S0) as A.
  pose proof (masked _ _ H 79 _ _ _ _ _ ltac:(lia) (expand79 d st) row56751 S1) as B1.
  pose proof (combine (L 56752 333 392) (L 56750 329 383) (L 56751 329 384) _
      ltac:(vm_compute;reflexivity) A B1) as J.
  exact (read_word _ _ H (L 56752 333 392) 79 _ ltac:(vm_compute;auto) J).
Qed.
Theorem port2 : flag st 56756 = true ->
  routed st 53218 53444 (if flag st 56729 then word st 236950 else word st 236955)
    (if flag st 56729 then word st 236949 else word st 236954).
Proof.
  intro M. pose proof (route2 _ _ H M) as Y. destruct (flag st 56729) eqn:U.
  - rewrite (winner56752 _ _ H U) in Y.
    pose proof (entry (word st 236950) (word st 236949) (word st 236951) (word st 236948) (word st 56733)
      (proj1 (PhysicalPc.get _ _ H 236950 32 849 978 ltac:(vm_compute;auto)))
      (proj1 (PhysicalPc.get _ _ H 236949 7 849 977 ltac:(vm_compute;auto)))) as [F J].
    split;[rewrite <- F;exact (proj1 Y)|rewrite <- J;exact (proj2 Y)].
  - rewrite (younger2 M U) in Y.
    pose proof (entry (word st 236955) (word st 236954) (word st 236956) (word st 236953) (word st 56745)
      (proj1 (PhysicalPc.get _ _ H 236955 32 849 983 ltac:(vm_compute;auto)))
      (proj1 (PhysicalPc.get _ _ H 236954 7 849 982 ltac:(vm_compute;auto)))) as [F J].
    split;[rewrite <- F;exact (proj1 Y)|rewrite <- J;exact (proj2 Y)].
Qed.
End Run.
End ExMulPipe.
