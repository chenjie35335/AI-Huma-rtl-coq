From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots.
Import Frame Bus.
From Huma Require Import HumaDutPriority HumaDutEdge HumaDutEdgeRetire.

From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutLoadDecode.
From Huma Require Import HumaDutFaultData HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutIrqWinner HumaDutOrdinaryEntry HumaDutPipelineWidth HumaDutGprOrigin
 HumaDutGprOriginMatch HumaDutStqFastTypeQNoA.
From Huma Require Import HumaDutPipelineStore.
From Huma Require Import HumaDutPipelineFetchReport HumaDutPipelineStorePorts
 HumaDutPipelineStoreMasks HumaDutStqWrite HumaDutPipelineAddress HumaDutPipelineStore
 HumaDutStqFastTypeQBSingleChecker.

From Huma Require Import HumaDutStqTrace HumaDutStqHistory HumaDutStqStaHistory HumaDutStqStaResult
 HumaDutStqStaWitness HumaDutStqFastTypeQBFPacket HumaDutFrontRetired HumaDutMatchReplay
 HumaDutLoadAddress HumaDutStqFastPayload HumaDutStoreDecode HumaDutStqFastOutputs HumaDutEdgeRetire
 HumaDutStoreLanes HumaStore.
From Huma Require Import HumaDutStqFastTypeQBHeldChecker HumaDutStoreDecodeData HumaDutMemStep HumaDutStqWrite.
From Huma Require Import HumaDutPipelineStoreStrobe HumaDutPipelineStoreReport
 HumaDutPipelineStoreExact HumaDutPipelineStoreChecker HumaDutPipelineOrdinaryExact
 HumaDutPipelineSv32Store HumaDutPipelineClosure HumaDutChecker.
From Huma Require Import HumaDutPipelineStoreLanes HumaDutPipelinePulseStore
 HumaDutPipelinePulseEvidence HumaDutPipelineStoreControl HumaDutPipelineRegular
 HumaDutPipelineIrqAdmits HumaDutPipelineTrapEvent HumaDutIrqExact HumaDutCsrIrq HumaDutLdEnable.
From Huma Require Import HumaDutPipelineStoreBundle HumaDutPipelineStoreSplit.
From Huma Require Import HumaDutPipelineStorePhysical HumaDutPipelineDataEffective
 HumaDutStqStaReference HumaDutStqDataVersion HumaDutPipelineWidth HumaDutPipelineStoreMasks
 HumaDutPipelineFetchReport HumaDutPipelineSv32Store HumaDutReadRoute HumaDutLoadDecode
 HumaDutCapture HumaDutCapture0 HumaDutReadTrace HumaDutRs2 HumaDutNoWrite HumaDutSequential HumaDutFetchLine HumaDutLoadFetch.
From Huma Require Import HumaDutStqFastTypeQBPayload HumaDutStqFastTypeQBPayloadAge
 HumaDutStqFastTypeQBPayloadRoutes HumaDutStqFastTypeQBHeldReplay HumaDutStqFastTypeQBStdNormal
 HumaDutStqFastTypeQBWakeName HumaDutStqFastTypeQBFProducer HumaDutStqDataHistory HumaDutStqDataResolve
 HumaDutStqDataProducer HumaDutStqDataIssue HumaDutStqDataPrf HumaDutStqDataSelect HumaDutStqHistory
 HumaDutStqTrace HumaDutStqWrite HumaDutPipelineStorePorts HumaDutPipelinePulseEvidence
 HumaDutNpcDeepLdIqNetworks HumaDutStqDataTag HumaDutFrontRetired HumaDutPipelineStoreBefore.
From Huma Require Import HumaDutSharedIssue HumaDutGprOriginCommit.
From Huma Require Import HumaDutNpcDeepStaTlbRsIssue HumaDutNpcDeepStaTlbBase
 HumaDutNpcDeepStaTlbClosed HumaDutPipelinePulseStore HumaDutAddMove HumaDutPipelineOperandGrant.
From Huma Require Import HumaDutStqFastTypeQBFResponse HumaDutStqFastTypeQBPayloadReady
 HumaDutNpcDeepStaTlbSv32 HumaDutNpcDeepStaTlbMap HumaDutNpcDeepStaTlbStore
 HumaDutNpcDeepStaTlbRsReference HumaDutNpcDeepStaTlbPrfMux HumaDutNpcDeepStaTlbOperand
 HumaDutNpcDeepStaTlbDispRetire HumaDutStqStaReg HumaDutPipelineStoreLeaf HumaDutPipelineLoadBase
 HumaDutPipelineLoadPaActual HumaDutMatchPath HumaDutPipelineStoreSample HumaDutStqStaMode HumaDutPtwNextRefFault.
From Huma Require Import HumaDutPipelineStoreWalkOrigin HumaDutPipelineDataMatch
 HumaDutNpcDeepStaTlbDispValue HumaDutNpcDeepStaTlbDispDecode HumaDutNpcDeepStaTlbRecord
 HumaDutNpcDeepStaTlbLane HumaDutNpcDeepStaTlbMode HumaDutPipelineClosure HumaDutStqFastTypeStore.
From Huma Require Import HumaDutPipelineStoreBase HumaDutPipelineLoadBase HumaDutPipelineStoreLocal
 HumaDutPipelineStoreSample HumaDutPipelineWakeFind HumaDutPipelineIntegerReplay HumaDutPipelineIntegerCross
 HumaDutPipelineRegisterReference HumaDutStqFastTypeQBPaidResident HumaDutWbRobNonzero HumaDutRobDonePhysical
 HumaDutStqFastTypeQBWakeLaunch HumaDutNpcDeepStaTlbDispatchVA HumaDutStqFastTypeQBWidthHistory
 HumaDutLdOwnerRead HumaStore.
From Huma Require Import HumaDutPipelineStoreWalkVa HumaDutPipelineRecentValue HumaDutPipelineConsumer
 HumaDutPipelineIntegerWbCross HumaDutPipelineStoreBoth HumaDutPipelinePulseCheck HumaDutPipelinePulseRetire HumaDutPipelinePulseFinal
 HumaDutNpcDeepStaTlbBusyEffective HumaDutNpcDeepStaTlbRsNames HumaDutCsrPathIqRs1 HumaDutMatchPath HumaDutNpcDeepStaTlbPrfMux.
From Huma Require Import HumaDutPipelinePulseOrigin.
Module PipelineStoreWalkVpn.
Import StqFastTypeQBPayload StqFastTypeQBPayloadAge PipelineWakeFind.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let base:=AddMove.version old j i x.
Let page:=PipelineStoreWalkVa.page env s j.
Definition collision:=exists t b m p,span env s j i (S t) b /\ last (sta env s j i) (S t) j m p /\
 0<snd base<128 /\ PipelinePulseEvidence.hit env s t (snd base) m /\
 exists h d z,(h<m /\ z<18 /\ 17<=stamp h z)%nat /\ pulse s t (snd base) h d z /\
 PipelinePulseOrigin.conflict s h z d /\ PipelineIntegerWbCross.changed s (stamp h z) m (fst base) d (snd base).
Definition risk:=collision /\ page (PipelineRecentValue.alternate s base)<>page (StqDataVersion.fetch s base).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis T:LdEnable.trap old=false.

Hypothesis K:StqProtocol.stores (LoadHistory.key x)=true.
Let P:=DutEdge.previous _ _ _ _ L.
Let Plain:=StqFastTypeQNoA.plain _ _ _ _ P N.
Lemma exact:PipelineStoreWalkVa.risk env s j <-> risk.
Proof.
 split.
 - intros (t&b&m&p&B&M&V&Diff). fold old i x base page in V,Diff.
   pose proof (proj1 M) as Age.
   destruct (address_hit _ _ _ _ _ _ _ _ _ P B Age (proj1 (proj2 M))) as (Port&Trig&Links).
   destruct (NpcDeepStaTlbDispatchVA.dispatch init env s j i (S t) b m p P Plain B ltac:(lia) Port Trig Links)
     as (t0&J&Route&Kind). injection J as J. subst t0.
   pose proof Route as [r [_ [_ W]]].
   pose proof (proj1 (StqFastTypeQBWidthHistory.earlier _ _ _ _ _ _ W)) as Q.
   pose proof (StqFastTypeQBPaidResident.location _ _ _ _ _ _ _ P (proj1 B)) as O.
   assert (A:WbRobNonzero.allocated_lane s j (RobPhysical.index old i) t b).
   { exact (conj (conj (proj1 (proj1 O)) (conj (proj1 (proj2 (proj1 B))) (proj2 (proj2 (proj1 O))))) (proj2 O)). }
   assert (Ne:NpcDeepLdIqNetworks.read (fst(s m)) (snd base)<>StqDataVersion.fetch s base).
   { intro Eq. exact (Diff (f_equal page Eq)). }
   assert (Hit:PipelinePulseEvidence.hit env s t (snd base) m).
   { apply (PipelinePulseFinal.locate _ _ _ _ L N0 t (snd base) m ltac:(lia)).
     apply not_true_iff_false. intro C. exfalso. apply Ne.
     pose proof (PipelinePulseRetire.checked env s t (snd base) m C) as Read.
     assert (G:NpcDeepStaTlbBusyEffective.inputs env s t (snd base) m).
     { intros y w u H Y0. apply (PipelineStoreBoth.resolve _ _ _ _ L N0).
       - unfold stamp. destruct (u<?4)%nat;lia.
       - exact (Read y w u H Y0). }
     pose proof (proj1 (NpcDeepStaTlbRsIssue.name _ _ _ _ L E t b m p N B ltac:(lia) Port Route Kind)) as Name.
     pose proof (proj1 (NpcDeepStaTlbRsNames.value _ _ _ _ _ _ _
       (MatchPath.earlier _ _ _ _ m P ltac:(lia)) (proj1 (proj1 (proj2 O))) Port Route Kind)) as Tag.
     assert (Y0:word (fst(s(S t))) (CsrPathIqRs1.ren b)=snd base) by exact (eq_trans (eq_sym Tag) Name).
     unfold base,AddMove.version in V,G,Y0 |- *. fold old i x.
     destruct (bitSlice x 15 20=?0) eqn:C0;[cbn in V;lia|]. apply Z.eqb_neq in C0.
     pose proof (bitSlice_bounds 15 20 x) as D0. change (0<=bitSlice x 15 20<32) in D0.
     exact (NpcDeepStaTlbBusyEffective.read init env s j i t b m (bitSlice x 15 20) p x L E
       (proj1 (Slots.on_trace _ _ _ _ L)) (StqFastTypeQNoA.plain _ _ _ _ L N0)
       A ltac:(lia) eq_refl Port Route Kind ltac:(lia) V Y0 G). }
   pose proof Hit as (h&z&u&q&[U [Z [StampEq StampTime]]]&Bounds&Bad&Y&_).
   pose (d:=Z.to_nat (LdOwnerRead.index (fst(s(S(S u)))) q)).
   pose proof (PipelineIntegerWbCross.later _ _ _ _ L E N0 t b m false h d z A ltac:(lia) V (conj U Z) Y Ne) as R.
   split.
   + exists t,b,m,p. refine (conj B (conj M (conj V (conj Hit _)))).
     exists h,d,z. split;[lia|]. exact (conj Y (conj (PipelinePulseOrigin.found _ _ _ _ _ StampEq StampTime Bounds Bad) R)).
   + pose proof (PipelineRecentValue.value _ _ _ _ L E N0 t d h z m false
      (PipelineConsumer.address env s j (S t) b m p K B V M) ltac:(lia) Y R) as W0.
     change (NpcDeepLdIqNetworks.read (fst(s m)) (snd base)=PipelineRecentValue.alternate s base) in W0.
     rewrite <-W0. exact Diff.
 - intros [(t&b&m&p&B&M&V&_&h&d&z&J&Y&_&R) D].
   exists t,b,m,p. refine (conj B (conj M (conj V _))).
   pose proof (PipelineRecentValue.value _ _ _ _ L E N0 t d h z m false
      (PipelineConsumer.address env s j (S t) b m p K B V M) ltac:(pose proof (proj1 M);lia) Y R) as W0.
   change (NpcDeepLdIqNetworks.read (fst(s m)) (snd base)=PipelineRecentValue.alternate s base) in W0.
   rewrite <-W0 in D. exact D.
Qed.
Lemma origin (D:StqStaMode.direct old=false) (Permit:PipelineSv32Store.permit old i=true) (No:~risk):
 exists k n,(0<k<j)%nat /\ (n<3)%nat /\ NpcDeepStaTlbMode.valid (fst(s k)) (NpcDeepStaTlbLane.path_at n) /\
 NpcDeepStaTlbRecord.origin s j i k n /\
 PipelineDataMatch.va (fst(s k)) (4+n)%nat=bitSlice (PipelineDataEffective.address env s j) 12 32.
Proof.
 exact (PipelineStoreWalkVa.origin _ _ _ _ L E N T K D Permit (fun X=>No (proj1 exact X))).
Qed.
End Trace.
End PipelineStoreWalkVpn.
