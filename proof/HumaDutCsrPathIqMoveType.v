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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutStateNextBundlePins HumaDutStateNextBundle HumaDutPc
 HumaDutStateNextRefine HumaDutStateNextOverwrite HumaDutStateNextCollision
 HumaDutArb HumaDutArbWriter HumaDutArbHistory HumaDutArbResults HumaDutArbReplay HumaDutPrfWriter.
From Huma Require Import HumaDutStateNextTimeline HumaDutStateNextVisible
 HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutWbRobOrigin HumaDutWbRobRetained
 HumaDutRobDonePhysical HumaDutRobDoneCursor HumaDutRobDonePort HumaDutMatchDispatch.
From Huma Require Import HumaDutStateNextOwner HumaDutStateNextProducer HumaDutWbRobEdge
  HumaDutWbRobAlloc HumaDutWbRobTagTrace HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutStateNextLocal HumaDutStateNextAge HumaDutStateNextInvariant
 HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite
 HumaDutWbRobEnqueue HumaDutWbRobOwned HumaDutWbRobDispatch HumaDutWbRobGeneration
 HumaDutWbRobHistory HumaDutWbRobOrdinary HumaDutRobDoneEnqueue HumaDutRobDoneRetention
 HumaDutRobDoneAllocation HumaDutRobDoneSurvivor HumaDutRobDoneHistory.
From Huma Require Import HumaDutWbRobMask HumaDutGprOrigin HumaDutGprOriginCert
 HumaDutGprOriginMatch HumaDutMatchDecode HumaDutTrapLogic HumaDutReadRoute.
From Huma Require Import HumaDutGprPermitTree.
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchReplay HumaDutGprPermitEval
 HumaDutMatchPath HumaDutMatchMux HumaDutGprCommit HumaDutWb.
From Huma Require Import HumaDutGprPermitFlow HumaDutGprPermitPins HumaDutGprPermit
 HumaDutMatchRoutes HumaDutGprOriginLink HumaDutReclaim HumaDutArbKill HumaDutCsrIrq.
Import GprPermitTree GprPermitFast GprPermitEval.
From Huma Require Import HumaDutGprPositiveMask.
From Huma Require Import HumaDutGprPositivePins.
From Huma Require Import HumaDutGprPositiveBit.
From Huma Require Import HumaDutGprPositiveOp.
From Huma Require Import HumaDutGprPositiveFields.
From Huma Require Import HumaDutGprPositiveFlow HumaDutStqFastTypeFault.
From Huma Require Import HumaDutMoveFlow HumaDutMoveLatch HumaDutStateNextFresh HumaDutStateNextInput HumaDutStateNextSource HumaDutTrapLogic HumaDutCsrIrq HumaDutGprPermitPins HumaDutMatchFtqLogic HumaDutNpcDeepFlow HumaDutNpcDeepBundle HumaDutNpcDeepVector.
From Huma Require Import HumaDutStqFastTypeTree HumaDutStqFastTypeGate HumaDutStqFastTypePins HumaDutStqFastTypeQCutPath.
From Huma Require Import HumaDutMoveGate.
From Huma Require Import HumaDutNpcDeepSrcFlow.
From Huma Require Import HumaDutMoveShape HumaDutCsrPathFlow HumaDutCsrPathId HumaDutNpcNextCond
 HumaDutNpcNextExpect HumaDutWbRobGroup HumaDutWbRobOrdinary.
Module CsrPathIqMoveType.
Import MoveGate MoveShape.
Definition nodes := [
 ((L 167929 2 331), (L 256316 863 234), (L 256327 863 245), (L 167931 17 311), (L 167934 2 335));
 ((L 168142 2 543), (L 256345 863 263), (L 256356 863 274), (L 168153 18 1), (L 168158 2 547));
 ((L 168306 2 761), (L 256374 863 292), (L 256385 863 303), (L 168309 18 109), (L 168314 2 765));
 ((L 168423 2 985), (L 256403 863 321), (L 256414 863 332), (L 168430 19 10), (L 168432 2 989));
 ((L 168679 2 1215), (L 256432 863 350), (L 256443 863 361), (L 168681 19 118), (L 168683 2 1219));
 ((L 168811 3 51), (L 256461 863 379), (L 256472 863 390), (L 168814 20 25), (L 168819 3 55));
 ((L 168967 3 293), (L 256490 863 408), (L 256501 863 419), (L 168971 20 133), (L 168974 3 297));
 ((L 169131 3 540), (L 256519 863 437), (L 256530 863 448), (L 169134 21 39), (L 169138 3 544))].
Definition pins_at i:=nth i nodes (L 0 0 0,L 0 0 0,L 0 0 0,L 0 0 0,L 0 0 0).
Definition wires i :=
 let u:=fst(fst(fst(fst(pins_at i)))) in let a:=snd(fst(fst(fst(pins_at i)))) in let v:=snd(fst(fst(pins_at i))) in let j:=snd(fst(pins_at i)) in let c:=snd(pins_at i) in
 id a=CsrPathFlow.dec CsrPathFlow.Kind i /\ atwidth a 5 /\ atwidth v 1 /\ atwidth c 1 /\
 NpcNextExpect.eq5 u a 3 /\ WbRobGroup.both j u v /\ WbRobGroup.both (pin i 20) j c.
Lemma all i : (i<8)%nat -> wires i.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]). lia. Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma add i:(i<8)%nat -> StateNextInput.elim st i=true ->
 CsrPathFlow.db CsrPathFlow.Kind st i=3.
Proof.
 intros I A. destruct (layout _ I) as (V&M&S&J&F).
 destruct (checked _ I) as (U&W&T13&T14&T15&T16&T17&T18&T20&T22&D19&D21&D0&D1&D2&D3&D4&D5&D6&D8&D9&D10&D11).
 pose proof (MoveShape.src _ _ H _ _ U D6) as B6. pose proof (MoveShape.imm _ _ H _ _ W D11) as B11.
 pose proof (tap_bit _ _ H _ _ _ T13) as B13.
 pose proof (tap_bit _ _ H _ _ _ T14) as B14.
 pose proof (tap_bit _ _ H _ _ _ T15) as B15.
 pose proof (tap_bit _ _ H _ _ _ T16) as B16.
 pose proof (tap_bit _ _ H _ _ _ T17) as B17.
 pose proof (tap_bit _ _ H _ _ _ T18) as B18.
 pose proof (tap_bit _ _ H _ _ _ T20) as B20.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ D19 B20 (MoveShape.funct _ _ H _ _ T22 D21)) as B19.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ D10 B19 B11) as B10.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ D9 B10 B18) as B9.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ D8 B9 B17) as B8.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ D5 B8 B6) as B5.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ D4 B5 B16) as B4.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ D3 B4 B15) as B3.
 pose proof (TrapLogic.band _ _ H _ _ _ _ _ _ _ D2 (RobFlags.bit_at _ _ H _ V) B3) as B2.
 pose proof (gate_and _ _ H _ _ _ _ _ _ _ D1 B2 B14) as B1.
 pose proof (gate_and _ _ H _ _ _ _ _ _ _ D0 B1 B13) as B0.
 pose proof (ReadRoute.bit_value _ _ _ _ B0) as E. rewrite M in E.
 unfold StateNextInput.elim in A. rewrite A in E. symmetry in E.
 repeat match goal with X: _ && _ = true |- _=>apply andb_true_iff in X as [? ?] end.
 assert (T:flag st (id (pin i 20))=true) by assumption.
 pose proof (all _ I) as C. unfold wires in C.
 destruct (pins_at i) as [[[[u a] v] j] c]. cbn [fst snd] in C. destruct C as (K&TA&TV&TC&Eq&JJ&DD).
 pose proof (PhysicalPc.get _ _ H _ _ _ _ TA) as P.
 pose proof (NpcNextCond.equal _ _ H _ _ _ _ 5 _ 3 Eq ltac:(lia) P) as R.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ JJ R (tap_bit _ _ H _ _ _ TV)) as Q.
 pose proof (ReadRoute.bit_value _ _ _ _ (CsrIrq.land _ _ H _ _ _ _ _ _ _ DD Q (tap_bit _ _ H _ _ _ TC))) as Y.
 rewrite T in Y. symmetry in Y. apply andb_true_iff in Y as [Y _]. apply andb_true_iff in Y as [Y _]. apply Z.eqb_eq in Y.
 change (StqWrite.cut (word st (CsrPathFlow.dec CsrPathFlow.Kind i)) 0 5=3).
 rewrite <-K,Y. reflexivity.
Qed.
End Circuit.
Lemma kind init env s t i p : DutTrace.legal init env s t -> (i<8)%nat ->
 StateNextSource.selected env s i t p -> StateNextInput.elim (fst(s p)) i=true ->
 StqWrite.cut (WbRobOrdinary.packet s t i) 109 5=3.
Proof.
 intros L I. change (StateNextSource.selected env s i t p -> StateNextInput.elim (fst(s p)) i=true ->
 CsrPathFlow.wb CsrPathFlow.Kind (fst(s t)) i=3).
 induction t as [|t IH];intros (B&R&Z&D&U) E;[lia|].
 rewrite (CsrPathFlow.dispatch _ _ _ _ _ _ L I).
 destruct (Nat.eq_dec p (S t)) as [->|N].
 - rewrite R,Z. destruct (Frame.at_edge _ _ _ _ L) as [d H]. exact (add _ _ H _ I E).
 - destruct (U (S t) ltac:(lia)) as [A G]. rewrite A,G,(CsrPathFlow.latchR _ _ _ _ _ _ L I).
   apply (IH (DutEdge.previous _ _ _ _ L));[|exact E].
   split;[lia|]. refine (conj R (conj Z (conj D _))). intros q T. apply U;lia.
Qed.
End CsrPathIqMoveType.
