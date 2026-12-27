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
From Huma Require Import HumaDutExAluArb HumaDutRobDoneGrant HumaDutExMulResult HumaDutStatusBits HumaDutCsrIrq.
From Huma Require Import HumaDutCsrPathResult HumaDutCsrNormalData HumaDutCsrWrite HumaDutWbRobPacket HumaDutWbRob.

Module StqFastTypeQBFwdConflict.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma choose : flag st 89879=false -> word st 53565=word st 165934.
Proof.
 intro F. pose proof (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto)) as X.
 rewrite F in X. destruct (PhysicalPc.get _ _ H 165934 32 14 707 ltac:(vm_compute;auto)) as [Y V].
 assert (A:rd d st 53565=value 32 (word st 165934)).
 { apply (Frame.compute _ _ H 53565 32 288 69
   (VExprCond (node 89879) (RV.lit 32 4294967295) (node 165934)) _ ltac:(vm_compute;reflexivity)).
   apply Pack.resize_same;[lia|exact Y|].
   unfold ev,node. cbn [evalExpr]. unfold PhysicalGuard.read in X. unfold rd in V. rewrite X,V. reflexivity. }
 exact (ExMulWinner.read_word _ _ H (L 53565 288 69) 32 _ ltac:(vm_compute;auto) (conj Y A)).
Qed.
Lemma conflict x m b :
  proper 32 x ->
  drives m 32 (VExprBinOp VBinBAnd (tap_expr 32 x) (node 53565)) ->
  drives b 1 (VExprUniOp VUniOr (op m)) ->
  B (id b) (negb (Z.land (pick st 32 x) (word st 53565) =? 0)).
Proof.
  intros X M T. destruct (good_tap _ _ H 32 x ltac:(lia) X) as [V A].
  destruct (PhysicalPc.get _ _ H 53565 32 288 69 ltac:(vm_compute;auto)) as [W D].
  set (r:=Z.land (pick st 32 x) (word st 53565)).
  assert (L:r mod 2^32=r).
  { unfold r. rewrite <- Z.land_ones,<- Z.land_assoc,Z.land_ones,(Z.mod_small _ _ W) by lia. reflexivity. }
  assert (G:rd d st (id m)=value 32 r).
  { apply (compute _ _ H _ _ _ _ _ _ M). apply Pack.resize_same;[lia| |].
    - rewrite <- L. apply Z.mod_pos_bound;lia.
    - unfold ev. cbn [evalExpr]. fold (ev d st). rewrite A.
      change (ev d st (node 53565) = value 32 (word st 53565)) in D. rewrite D.
      change (value 32 (Z.land ((pick st 32 x mod 2^32) mod 2^32) ((word st 53565 mod 2^32) mod 2^32)) = value 32 r).
      rewrite !Z.mod_mod,(Z.mod_small _ _ V),(Z.mod_small _ _ W) by lia. reflexivity. }
  apply (compute _ _ H _ _ _ _ _ _ T). unfold ev,op,node,RV.resize,RV.cast.
  cbn [evalExpr]. unfold rd in G. rewrite G.
  change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (negb (r mod 2^32 =? 0))))) =
    value 1 (Z.b2z (negb (r =? 0)))).
  rewrite L. destruct (r =? 0);reflexivity.
Qed.

Lemma clear x y h k :
 atwidth x 32 -> atwidth y 32 ->
 drives h 32 (VExprBinOp VBinBAnd (op x) (op y)) ->
 Z.land (word st (id x)) k=0 -> Z.land (word st (id h)) k=0.
Proof.
 intros U W D F. destruct x as [x p n], y as [y q m], h as [h j i].
 pose proof (CsrWrite.same _ _ _ _ (CsrNormalData.wiring32 d st H h j i _ _
    (CsrNormalData.clear_bits d st (node x) (node y) _ _ (PhysicalPc.get _ _ H _ _ _ _ U)
     (PhysicalPc.get _ _ H _ _ _ _ W)) D)) as M.
 change (Z.land (word st x) k=0) in F. change (Z.land (word st h) k=0).
 change (word st h=Z.land (word st x) (word st y)) in M.
 rewrite M,<-Z.land_assoc,(Z.land_comm (word st y)),Z.land_assoc,F,Z.land_0_l. reflexivity.
Qed.
End Run.
End StqFastTypeQBFwdConflict.
