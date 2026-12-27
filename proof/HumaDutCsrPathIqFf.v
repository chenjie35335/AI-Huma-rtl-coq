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
From Huma Require Import HumaDutGprPositiveReplay HumaDutGprAddr HumaDutRdPlan HumaDutRdLookup
 HumaDutRdDecode HumaDutNoWrite HumaDutUpper HumaDutResultRd HumaDutLoadDecode HumaDutUValue.
From Huma Require Import HumaDutGprPositiveLookup HumaDutGprOriginCommit HumaDutFetchLine
 HumaDutExLoadReplay HumaDutChecker HumaDutCapture0.
From Huma Require Import HumaDutGprPositiveAddress HumaDutStqFastTypePf HumaDutCsrEvent HumaDutGprSplit
 HumaDutGprData HumaDutGprTrace HumaDutRobMask.
From Huma Require Import HumaDutGprPositive HumaDutStqFastTypeRetire HumaDutLdEnable
 HumaDutLdStep HumaDutRdStep HumaDutExDivRoute HumaDutWbRobExplain HumaDutWbRobExecution
 HumaDutWbRobTransition HumaDutWbRobLoadFire HumaDutWbRobFall HumaDutWbRobNonzero
 HumaDutWbRobExclusive HumaDutWbRobPacket HumaDutWbRobCommit HumaDutWbRob
 HumaDutArbIssue HumaDutArbExec HumaDutArbInteger HumaDutArbProducer HumaDutArbKill.
From Huma Require Import HumaDutGprIqLayout HumaDutGprIqStage HumaDutGprOpIqPacket HumaDutMatchDiagTrace.
Module CsrPathIqFf.
Import MatchTree MatchExtract GprIqLayout GprIqStage WbRobMask.
(* CSR-specific IQ projections using the same 64-entry physical layout. *)
Inductive field_id:=Rob | Addr | Zimm | Fn | Mode | Op.
Definition controls:=[Rob;Addr;Zimm;Fn;Mode;Op].
Definition width p:=match p with Rob=>7|Addr=>12|Zimm=>32|Fn=>3|Mode=>1|Op=>5 end.
Definition start p:=match p with Rob=>19|Addr=>26|Zimm=>75|Fn=>114|Mode=>118|Op=>0 end.
Definition delta p:=match p with Rob=>16|Addr=>2|Zimm=>10|Fn=>8|Mode=>23|Op=>14 end.
Definition location i p:=regcell (GprIqLayout.base i+delta p).
Definition ff_b (f:lookup_fn) i p:=
 let l:=location i p in let w:=width p in
 match f (ReadZero.page l) (idx l) with
 | Some (RV.Eqn k z true None e) =>
    (k=?id l) && (z=?w) && GprPermitFast.same e (RV.resize w (tap_expr w (t (dst (cell i)) 165 (start p))))
 | _=>false end.
Lemma certificate: let f:=cache GprIqLayout.ps in
 forallb (fun i=>forallb (ff_b f i) controls) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wired i p: (i<64)%nat ->
 Capture.ff (width p) (GprIqLayout.full (location i p) (width p)) (t (dst (cell i)) 165 (start p)).
Proof.
 intro I. destruct (verified _ I) as (_&_&_&D&_).
 assert (P:In p controls) by (unfold controls;destruct p;cbn;auto 10).
 pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) certificate i
   (proj2 (in_seq 64 0 i) ltac:(lia))) p P) as F.
 unfold ff_b in F. cbv zeta in F. rewrite cache_ok in F.
 split;[reflexivity|]. split;[destruct p;cbn [width];lia|].
 split.
 - split;[exact (width_of _ _ _ D)|].
   destruct p;cbn [width start Capture.len Capture.shifted offset size t];vm_compute;repeat constructor;discriminate.
 - change (row_at cells (ReadZero.page (location i p)) (idx (location i p))=Some
    (RV.Eqn (id (location i p)) (width p) true None
      (RV.resize (width p) (Capture.rhs (width p) (t (dst (cell i)) 165 (start p)))))).
   destruct (row_at _ _ _) as [[k w [] [u|] e]|];try discriminate.
   rewrite !andb_true_iff,!Z.eqb_eq in F. destruct F as [[-> ->] A]. rewrite (GprPermitFast.same_ok _ _ A).
   destruct p;reflexivity.
Qed.
Lemma position i p : seek (stored i) (start p) (width p)=Some (id (location i p),0).
Proof. destruct p;reflexivity. Qed.
Lemma sampled d st next i p :
 observed d st -> DutEdge.updates d st next -> (i<64)%nat ->
 cut (held next i) (start p) (width p)=cut (word st (id (dst (cell i)))) (start p) (width p).
Proof.
 intros H U I. pose proof (Capture.capture _ _ _ H U _ _ _ (wired i p I)) as X.
 assert (A:word next (id (location i p))=cut (word st (id (dst (cell i)))) (start p) (width p))
    by (destruct p;exact X).
 destruct (fields _ I) as [W N].
 unfold held. rewrite (extract _ _ (start p) (width p) _ _ W ltac:(destruct p;cbn [start];lia)
    ltac:(destruct p;cbn [width];lia) ltac:(rewrite N;destruct p;cbn [start width];lia) (position i p)).
 rewrite A. change (cut (bitSlice (word st (id (dst (cell i)))) (start p) (start p+width p)) 0 (width p)=cut (word st (id (dst (cell i)))) (start p) (width p)). rewrite (nested _ (start p) (width p) 0 (width p)) by (destruct p;cbn [start width];lia).
 now rewrite Z.add_0_r.
Qed.
End CsrPathIqFf.
