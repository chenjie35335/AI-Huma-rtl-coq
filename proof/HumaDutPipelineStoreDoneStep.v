From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
Import StqUpdate StqWrite StqTrace.
From Huma Require Import HumaDutSqNextPins HumaDutSqNextControl HumaDutSqNextWbPins
 HumaDutRetire HumaDutReadTree HumaDutRobFlags HumaDutSqWbd HumaDutLoadAddress.
Import SqNextControl SqNextWbPins LoadLogic.
From Huma Require Import HumaDutWbRobMask.
From Huma Require Import HumaDutPipelineStoreDonePins HumaDutSqNextWb.
Module PipelineStoreDoneStep.
Import PipelineStoreDonePins.
Local Opaque paths SqNextPins.ports ports StqUpdate.all.
Definition low st q:=ff st q 5 1=0 /\ ff st q 7 1=0 /\ ff st q 10 1=0.
Definition quiet st q:=word st (id (b0 (route q)))=0 /\ word st (id (b2 (route q)))=0 /\ word st (id (b1 (route q)))=0.
Section Logic.
Variables d st:State.
Hypothesis H: observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma merge k a p q: drives k 1 (VExprBinOp VBinBOr (ref a) (slice p 64 q 1)) ->
 member (row_at cells) p 64 -> 0<=q<64 -> B (id a) false -> grab st p q 1=0 -> word st (id k)=0.
Proof.
 intros D T Q Z P. destruct (fragment _ _ H p 64 q 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) T) as [_ E].
 rewrite P in E. apply (Stq.result _ _ H _ _ _ _ D). change (B (id k) false).
 apply (compute _ _ H _ _ _ _ _ _ D).
 unfold ev,ref,node,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in E. unfold PhysicalGuard.read in Z. rewrite Z,E. reflexivity.
Qed.
Lemma quiet_step q: 0<=q<64 -> commit st q=false -> grab st issued q 1=0 -> grab st io q 1=0 -> low st q -> quiet st q.
Proof.
 intros Q C0 I0 M0 (E0&E2&E1).
 destruct (PipelineStoreDonePins.check q Q) as (L0&L2&L1&D0&Dx&Du&Dv&Dy&Do&Dg&Di&Dm&D2&D1&M&R&A&J&C&U&W).
 pose proof (SqNextWb.old d st H _ _ _ L0) as B0. rewrite E0 in B0.
 pose proof (SqNextWb.old d st H _ _ _ L2) as B2. rewrite E2 in B2.
 pose proof (SqNextWb.old d st H _ _ _ L1) as B1. rewrite E1 in B1.
 pose proof (StqWrite.flagbit _ _ H _ C) as CE. unfold commit in C0. rewrite C0 in CE.
 pose proof (Stq.conjunction _ _ H _ _ _ _ _ Dg CE (StqWrite.flagbit _ _ H _ J)) as Mark.
 pose proof (gate_or _ _ H _ _ _ _ _ _ _ Du B0 Mark) as PU.
 pose proof (gate_and _ _ H _ _ _ _ _ _ _ Dv (StqWrite.flagbit _ _ H _ M) B1) as PV.
 replace (0 =? 1) with false in PV by reflexivity. rewrite andb_false_r in PV.
 pose proof (gate_or _ _ H _ _ _ _ _ _ _ Dx PU PV) as PX.
 pose proof (Stq.conjunction _ _ H _ _ _ _ _ Do (StqWrite.flagbit _ _ H _ A) B2) as OK.
 replace (0 =? 1) with false in OK by reflexivity. rewrite andb_false_r in OK.
 pose proof (Stq.conjunction _ _ H _ _ _ _ _ Dy OK (StqWrite.flagbit _ _ H _ R)) as PY.
 pose proof (gate_or _ _ H _ _ _ _ _ _ _ D0 PX PY) as Out.
 pose proof (gate_and _ _ H _ _ _ _ _ _ _ Di B2 (StqWrite.flagbit _ _ H _ U)) as ISS.
 pose proof (gate_and _ _ H _ _ _ _ _ _ _ Dm B1 (StqWrite.flagbit _ _ H _ W)) as MMW.
 split;[exact (Stq.result _ _ H _ _ _ _ D0 Out)|]. split.
 - exact (merge _ _ _ _ D2 ltac:(vm_compute;auto) Q ISS I0).
 - exact (merge _ _ _ _ D1 ltac:(vm_compute;auto) Q MMW M0).
Qed.
End Logic.
Lemma bits st q:
 fresh st q=true \/ quiet st q ->
 cut (SqNextWb.assembled st q) 0 1=Z.b2z false /\
 cut (SqNextWb.assembled st q) 2 1=Z.b2z false /\
 cut (SqNextWb.assembled st q) 1 1=Z.b2z false.
Proof.
 intro Z. unfold SqNextWb.assembled,SqNextWb.packed. destruct (SqNextWb.live st q) eqn:L;[|repeat split].
 destruct Z as [F|[D0 [D2 D1]]].
 - unfold SqNextWb.live in L. rewrite F,andb_false_r in L. discriminate.
 - rewrite D0,D2,D1.
   repeat (rewrite cut_split by lia;
     cbv [Z.ltb Z.compare Pos.compare Pos.compare_cont Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double]).
   repeat rewrite cut_zero by lia. repeat split.
Qed.
Lemma zero st q n: (ff st q n 1 =? 1)=false -> ff st q n 1=0.
Proof.
 rewrite Z.eqb_neq. assert (0<=ff st q n 1<2) by (unfold ff;apply Z.mod_pos_bound;lia). lia.
Qed.
Theorem step init env s j q: DutTrace.legal init env s (S j) -> 0<=q<64 ->
 fresh (fst(s j)) q=true \/ quiet (fst(s j)) q -> low (fst(s(S j))) q.
Proof.
 intros L Q Z. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 destruct (SqNextWbPins.valid _ Q) as (_&_&_&_&_&_&B&_).
 destruct (PipelineStoreDonePins.check _ Q) as (L0&L2&L1&_).
 pose proof (SqNextWb.packed_value _ _ _ _ q (DutEdge.previous _ _ _ _ L) Q) as W.
 destruct (bits _ _ Z) as [X [Y T]]. unfold low. split;[|split];apply zero.
 - exact (SqNextWb.update d _ H _ q 5 0 _ U Q ltac:(lia) B L0 W X).
 - exact (SqNextWb.update d _ H _ q 7 2 _ U Q ltac:(lia) B L2 W Y).
 - exact (SqNextWb.update d _ H _ q 10 1 _ U Q ltac:(lia) B L1 W T).
Qed.
End PipelineStoreDoneStep.
