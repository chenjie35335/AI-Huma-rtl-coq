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
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutWbRobRest HumaDutWbRobEdge HumaDutWbRobRetained HumaDutWbRobAlloc
 HumaDutMatchTree HumaDutMatchDispatch HumaDutMatchMux HumaDutMatchRoutes HumaDutMatchLatch
 HumaDutMatchPath HumaDutStqWrite HumaDutCapture.
From Huma Require Import HumaDutGprOriginCert HumaDutGprOriginEdge HumaDutWbRobOrigin.
From Huma Require Import HumaDutGprCommit HumaDutWb HumaDutRobMask HumaDutRobFlags
 HumaDutCsrIrq HumaDutRobDoneIndex HumaDutRobDoneBase HumaDutRobDoneCursor HumaDutRobDonePort
 HumaDutRobDonePhysical HumaDutSqNextFields HumaDutSqNextEntries HumaDutGprOriginDispatch
 HumaDutWbRobCapture HumaDutMatchHistory HumaDutMatchReplay HumaDutMatchWrite.
From Huma Require Import HumaDutCsrPathOldCert HumaDutCsrPathOldEdge HumaDutCsrPathOldDispatch
 HumaDutGprOrigin HumaDutStateNextRelease HumaDutStateNextRetiredTag HumaDutStateNextPushEvent HumaDutStateNextPushIndex.
Module CsrPathOldReplay.
Import GprOriginCert GprOrigin CsrPathOldCert CsrPathOldEdge CsrPathOldDispatch.
Definition old z:=StqWrite.cut z 133 7.
Theorem history start env snapshots j n :
  DutTrace.legal start env snapshots (S j) -> (n<128)%nat ->
  stored (fst (snapshots (S j))) n = old (replay snapshots (S j) n).
Proof.
  induction j as [|j IH];intros L N;pose proof (DutEdge.previous _ _ _ _ L) as Q;
    rewrite (capture _ _ _ _ _ L N).
  - rewrite (first _ _ _ Q). reflexivity.
  - rewrite (incoming_field _ _ _ _ _ Q N),(IH Q N).
    cbn [replay]. destruct (flag (fst (snapshots (S j))) PhysicalGuard.running);[|reflexivity].
    destruct (WbRobEdge.replaced (fst (snapshots (S j))) n);[|reflexivity].
    unfold selected_value,packet_at. destruct (WbRobOrigin.choice (fst (snapshots (S j))) n);
      [reflexivity|reflexivity].
Qed.
Lemma physical start env s j a v i:
 DutTrace.legal start env s (S j) ->
 StateNextRetiredTag.physical env s (S j) a v i ->
 let z:=GprOrigin.source s (S j) i in
 old z=v /\ GprOrigin.get z Permit=1 /\ GprOrigin.get z Suppress<>1.
Proof.
 intros L (E&[I [F _]]&N&_&_&_&_&T) z.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (StateNextRelease.retirement _ _ _ H I F) as [_ [P _]].
 rewrite (StateNextRelease.decision _ _ _ H I) in F. apply andb_true_iff in F as [X _].
 apply andb_true_iff in X as [_ X]. rewrite (RobMask.mask_bit _ _ H _ I) in X. apply negb_true_iff in X.
 split.
 - unfold z,GprOrigin.source. rewrite <- (history _ _ _ _ _ L N).
   set (n:=RobPhysical.index (fst(s (S j))) i) in *.
   assert (A:(n mod 8<8)%nat) by (apply Nat.mod_upper_bound;lia).
   assert (B:(n/8<16)%nat) by (apply Nat.div_lt_upper_bound;lia).
   rewrite <-T. symmetry.
   exact (SqNextFields.read _ _ H (n mod 8) (n/8) 88 (CsrPathOldCert.key n) 7 A B eq_refl).
 - unfold z. rewrite <- (GprOrigin.read _ _ _ _ _ Permit L I),<- (GprOrigin.read _ _ _ _ _ Suppress L I).
   exact (conj (proj1 (Z.eqb_eq _ _) P) (proj1 (Z.eqb_neq _ _) X)).
Qed.
End CsrPathOldReplay.
