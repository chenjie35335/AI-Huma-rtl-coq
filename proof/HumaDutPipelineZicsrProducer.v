From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots HumaDutEdge.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutCsrPathGroupDone HumaDutCsrPathReadValue HumaDutCsrPathResult
 HumaDutCsrPathPacket HumaDutStatusBits HumaDutGprPacket HumaDutResultPath.
From Huma Require Import HumaDutCsrPathGprRoute HumaDutCsrPathRequest HumaDutCsrPathProgress
 HumaDutCsrPathCompletion HumaDutCsrPathSerialLive HumaDutCsrPathClassHistory HumaDutWbRobRetained
 HumaDutWbRobExclusive HumaDutWbRobGeneration HumaDutWbRobOwned HumaDutWbRobTransition HumaDutWbRob
 HumaDutWbRobNonzero HumaDutWbRobOrdinary HumaDutLdEnable HumaDutPriority HumaDutRobDonePhysical
 HumaDutPrf HumaDutGprOrigin HumaDutGprOriginMatch HumaDutGprOriginCommit HumaDutRobFlags
 HumaDutCsrIrq HumaDutGprAddr HumaDutUValue HumaDutRdLookup HumaDutRdPlan HumaDutLoadHistory
 HumaDutResultRd HumaDutLoadDecode HumaDutChecker HumaDutCsrNormalImmediate HumaDutStoreRetirement
 HumaDutLoadFetch HumaDutCsrPathField HumaDutCsrPathDenied.
From Huma Require Import HumaDutCsrPathMarkAddress.

From Huma Require Import HumaDutCsrPathReadFamily HumaDutCsrPathCommit.
From Huma Require Import HumaDutCsrPathAllow HumaDutCsrPathDstIssue HumaDutSqNextReplay
 HumaDutStqFastTypeLink.
From Huma Require Import HumaDutCsrPathFreeRetire.
From Huma Require Import HumaDutCsrPathSnapInvariant.
From Huma Require Import HumaDutCsrPathRefReach HumaDutCsrPathSnapRepair HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutCsrPathPendingControl HumaDutNpcDeepTagUnited HumaDutRobDoneHistory.
From Huma Require Import HumaDutFrontRetired.
From Huma Require Import HumaDutCsrPathIqLimitReach.
From Huma Require Import HumaDutCsrPathIqOncePool HumaDutCsrPathIqPtrFinish.
From Huma Require Import HumaDutCsrPathIqPairControl.
From Huma Require Import HumaDutCsrPathGpr HumaDutPipelineResult HumaDutPipelineProductReplay
 HumaDutPipelineSeipOwner HumaDutStqFastTypeQNoA HumaDutReadZero HumaDutArbExec HumaDutArbReplay.
Module PipelineZicsrProducer.
Import Bus CsrPathReadFamily CsrPathRequest WbRobRetained CsrPathGprRoute.
Lemma path init env s k i f :
 DutTrace.legal init env s (S k) -> let old:=fst(s k) in let x:=instruction s k old i in
 let n:=RobPhysical.index old i in
 Priority.event (env k) (env (S k)) old i -> LdEnable.trap old=false ->
 candidate x=true -> bitSlice x 20 32=CsrPathReadFamily.address f ->
 GprOrigin.destination (GprOrigin.source s k i) (RobFlags.exceptions old i) (CsrIrq.taken old)<>0 ->
 StqFastTypeQNoA.rv32im s k -> RobFlags.kind old i=7 -> protected env s k n f ->
 ArbReplay.read s k i=value_at old f.
Proof.
 intros L old x n E N X Addr Writes R K Protect. pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (PipelineSeipOwner.contract _ _ _ _ _ L E R K) as G.
 assert (NZ:Prf.preg old i<>0).
 { refine (CsrPathFreeRetire.nonzero _ _ _ _ _ L E Writes _ (CsrPathSnapAllow.clean _ _ _ _ _ P (or_intror (StqFastTypeQNoA.plain _ _ _ _ P R)))).
   intros t m B. exact (proj2 (proj2 (CsrPathClassHistory.decoded _ _ _ _ _ L E K) _ _ B)). }
 pose proof (CsrPathDstIssue.mark _ _ _ Writes) as Mark.
 pose proof (proj1 (proj1 (orb_false_iff _ _) N)) as IRQ.
 destruct (CsrPathGroupDone.system _ _ _ _ _ L E IRQ (proj1 G) X) as (t&m&O&_).
 pose proof (proj1 (CsrPathCompletion.seed _ _ _ _ _ _ _ P O)) as A.
 refine (PipelineProductReplay.result_at _ _ _ _ _ _ L E IRQ _).
 refine (PipelineResult.run init env s k i (fun st z=>word st z=value_at old f)
    L E R NZ (proj2 (CsrPathClassHistory.decoded _ _ _ _ _ L E K)) _).
 intros u b B. destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ P A B) as [<- <-].
 intros j J C w l r I D Q.
 destruct (proj2 G t m O j J C) as [_ Port].
 destruct (Port w l r I D Q) as (Map&ALU&MUL).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ j P ltac:(lia))) as [d H].
 destruct (mapped _ _ _ _ _ H I Map) as [Z Val].
 unfold WbRob.enabled in D. rewrite Map in D.
 pose proof (CsrPathCompletion.port _ _ H D ALU MUL) as Live.
 destruct (read _ _ _ _ _ _ _ _ _ L E N X Addr O J (Protect t m O j J C) Live Mark)
    as (Run&Noflush&En&Dest&Data).
 destruct (CsrPathAllow.packet _ _ H _ Z Run Noflush Live ALU MUL) as (Al&Wr&Tag).

 destruct (WbRobNonzero.allocated_tag _ _ _ _ _ L E NZ) as (u&p&_&Owner&Y&Same).
 destruct (Owner _ _ A) as [-> ->].
 pose proof (eq_trans Tag Dest) as TD.
 refine (conj Al (conj (eq_trans Wr En) (conj TD _))).
 assert (NN:StatusBits.field (word (fst(s j)) 53201) 146 7<>0)
   by (rewrite (CsrPathResult.tag _ _ H Live ALU MUL),Dest,<-Y;exact NZ).
 assert (V:ReadZero.id (ArbExec.result r)=53437).
 { assert (Table: forallb (fun p=> negb (ReadZero.id (WbRob.completion (fst p))=?57471) || (ReadZero.id (ArbExec.result (snd (snd p)))=?53437)) WbRob.mapping=true) by (vm_compute;reflexivity).
   pose proof (proj1 (forallb_forall _ _) Table _ I) as U. cbn [fst snd] in U. rewrite Map,Z.eqb_refl in U. exact (proj1 (Z.eqb_eq _ _) U). }
 rewrite V. exact (eq_trans (CsrPathResult.value_out _ _ H Live ALU MUL NN) Data).
Qed.
End PipelineZicsrProducer.
