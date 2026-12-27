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
From Huma Require Import HumaDutCsrTrace HumaDutCsrRoute HumaDutCsrEvent
  HumaDutCsrSlots0 HumaDutCsrExact HumaDutCsrAlias HumaDutCsrReadonly
  HumaDutCsrWrite HumaDutCsrIrq HumaDutCsrStep HumaDutEdge.
Import CsrRoute PhysicalEvent.
From Huma Require Import HumaDutCsr HumaDutCsrCommands HumaDutLoadCore HumaDutLoadDecode
  HumaDutCsrSlots1 HumaDutCsrSlots2 HumaDutCsrSlots3 HumaDutCsrSlots4.
Import LoadLogic CsrCommands.
From Huma Require Import HumaDutBankRef HumaDutBankPins HumaDutEdgeRetire.
Import BankRef BankPins CsrWrite.
From Huma Require Import HumaDutBankDut HumaDutCsrPrecise HumaCsrBank HumaCsr.
Import PhysicalCsr.
Local Open Scope Z_scope.
From Huma Require Import HumaDutBankStep HumaDutCsrRead HumaDutCsrPins HumaDutLoadHistory
  HumaDutLoadFetch HumaDutRobFlags HumaDutReadRoute.
From Huma Require HumaEmbed.
From Huma Require Import HumaDutBankRead HumaDutTrapLogic HumaDutTrapAgreement HumaDutTrapPriority
  HumaDutTrapCases HumaDutLdEnable HumaDutInterrupt HumaDutRetire.
From Huma Require Import HumaDutPc HumaDutInput HumaDutSeqDecode.
From Huma Require Import HumaDutModeDut.
Import ModeDut.
From Huma Require Import HumaDutModeTrace.
From Huma Require Import HumaDutStatusBits HumaDutStatusData HumaDutStatusGate.
From Huma Require Import HumaDutArbMerge HumaDutWbBase.
From Huma Require Import HumaDutTrapNext HumaDutCsrNormalInject.
From Huma Require Import HumaCsrChecker HumaDutIrqEnabled.
From Huma Require Import HumaDutTrapNextWrite.
From Huma Require Import HumaDutIrqPack HumaDutIrqDeleg HumaDutIrqCapture HumaDutIrqCandidates.
From Huma Require Import HumaDutTrapNextReplay.
From Huma Require Import HumaDutTrapNextIrq HumaDutCsrNormalPort HumaDutSeip.
From Huma Require Import HumaDutIrqBits HumaDutReadZero.
From Huma Require Import HumaDutGrant HumaDutCsrNormalBuffer HumaDutCsrNormalHistory
 HumaDutCsrNormalReadDut HumaDutCsrNormalData LatestVisibleWrite.

From Huma Require Import HumaDutCsrNormalAlias HumaDutCsrNormalMasks HumaDutCsrNormalAligned HumaDutCsrNormalBitMatch HumaDutCsrNormalTrim HumaDutCsrNormalImmediate HumaDutCsrNormalOrigin.
Import StatusBits IrqPack CsrNormalData CsrNormalAlias.
Local Open Scope Z_scope.

From Huma Require Import HumaDutPriority HumaDutStoreRetirement HumaDutChecker.
From Huma Require Import HumaDutCsrPathReg HumaDutRead HumaDutRs1Rows
 HumaDutReadLanes HumaDutCapture HumaDutCapture0 HumaDutSlotsBank0 HumaDutFetchLine
 HumaDutStqDataVersion HumaDutArbReplay HumaDutCsrNormalSlotHistory HumaDutCsrNormalIssue
 HumaDutMatchRead.
Import Bus.
Local Open Scope Z_scope.
From Huma Require Import HumaDutCsrPathRs1 HumaDutCsrNormalSlotFields HumaDutPrfBank HumaDutPrfPort HumaDutStqDataProducer HumaDutArbResults HumaDutReadBank.
Import CsrNormalSlotFields Bus.
Local Open Scope Z_scope.
From Huma Require Import HumaDutCsrPathPrf HumaDutCsrPathForward HumaDutCsrNormalSlotGate
 HumaDutCsrNormalRequest HumaDutCsrNormalSlotMux HumaDutStqDataTag HumaDutStqDataForward
 HumaDutStqDataMerge HumaDutStqDataLive HumaDutStqDataWitness HumaDutStqDataMatchTag HumaDutStqDataResolve.
Import Bus CsrNormalSlotHistory.
Local Open Scope Z_scope.
From Huma Require Import HumaDutCsrPathProducer.
From Huma Require Import HumaDutCsrPathSource HumaDutArbProducer HumaDutArbHistory
 HumaDutWbRobExclusive HumaDutStqFastHistory HumaDutStqFastLate HumaDutStqFastUnique
 HumaDutStqFastMixed HumaDutStqDataArch.
From Huma Require Import HumaDutCsrPathHandoff HumaDutCsrPathIqByRetire HumaDutStqFastTypeQBDVersion HumaDutStqFastTypeQBDSample
 HumaDutWbRobNonzero HumaDutStateNextLocal HumaDutStateNextProducer HumaDutWbRobRetained HumaDutRobDonePhysical.
From Huma Require Import HumaDutCsrPathIqByAccount HumaDutCsrPathIqVersion HumaDutCsrPathIqVersionQuiet
 HumaDutStqFastMap HumaDutSpecCommit HumaDutCsrPathWindow HumaDutCsrPathLink HumaDutStateNextTimeline
 HumaDutCsrNormalHistory HumaDutStqDataVersion.
From Huma Require Import HumaDutCsrPathIqReserved.
From Huma Require Import HumaDutCsrPathIqDependency HumaDutCsrPathIqOrdered HumaDutCsrPathIqVersionWriter HumaDutRobDoneSpan.
From Huma Require Import HumaDutPipelineVersion HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutCsrPathIqAfterDisjoint.
Module CsrPathIqVersionCsr.
Import CsrPathPrf StqDataForward CsrPathHandoff StqFastTypeQBDVersion StqFastTypeQBDSample CsrPathIqByAccount.
Module Protection.
Import StateNextLocal.
Definition discipline := CsrPathIqAfterDisjoint.discipline.
Lemma quiet start env s k r :
 DutTrace.legal start env s (S (S k)) -> DutTrace.signal (env (S (S k))) reset_n_id 1 1 ->
 DutTrace.signal (env (S k)) reset_n_id 1 1 ->
 discipline s (S (S k)) -> 0<r<32 ->
 let a:=StqDataArch.tag_at (fst (s (S (S k)))) r in
 a<>0 -> ArbResults.results (fst (s (S k))) a=[].
Proof. exact (CsrPathIqAfterDisjoint.protected start env s k r). Qed.
End Protection.
Lemma stable init env s k h r q :
 DutTrace.legal init env s k -> DutTrace.signal (env k) reset_n_id 1 1 ->
 CsrPathWindow.live s h k -> CsrPathLink.unflushed s h k ->
 0<r<32 -> (last_load s h<=q<Nat.pred k)%nat -> Protection.discipline s (S q) ->
 let a:=StqDataArch.tag_at (fst(s k)) r in a<>0 -> ArbProducer.quiet (fst(s q)) a.
Proof.
 intros L U V W B Q D a N.
 destruct (CsrPathIqVersionQuiet.quiet _ _ _ _ _ r L U V W) as (J&A&R).
 destruct k as [|k];[lia|]. destruct q as [|q];[lia|].
 pose proof (WbRobRetained.prefix _ _ _ _ (S(S q)) L ltac:(lia)) as P.
 assert (E:a=StqDataArch.tag_at (fst(s(S(S q)))) r).
 { unfold a. rewrite (StqFastMap.architectural _ _ _ _ _ L B),(StqFastMap.architectural _ _ _ _ _ P B).
   apply SpecCommit.preserved;[lia|]. intros u Y. apply R. cbn [Nat.pred];lia. }
 assert (G:word (env (S q)) reset_n_id=1).
 { destruct (Nat.eq_dec (S q) (last_load s h)) as [->|].
   - exact (proj1 (Z.eqb_eq _ _) A).
   - exact (proj1 (R (S q) ltac:(lia))). }
 pose proof (DutEdge.previous _ _ _ _ P) as K.
 destruct (Frame.at_edge _ _ _ _ K) as [d H]. apply (proj2 (ArbResults.quiet _ _ _ H)).
 rewrite E in N |- *. exact (Protection.quiet _ _ _ _ r P
    (SpecCommit.running _ _ _ _ P (proj1 (R (S(S q)) ltac:(lia))))
    (SpecCommit.running _ _ _ _ K G) D B N).
Qed.
Definition provenance env s k old x :=
 let j:=cycle s k in let r:=bitSlice x 15 20 in let a:=arch old x in let st:=fst(s j) in
 (StqFastTypeQPlain.no_atomic s k \/ forall t m b p,WbRobNonzero.allocated_lane s k (RobPhysical.index old O) t m ->
    sampling env s (S t) m b p -> CsrPathIqDependency.source env s k O r p m \/ read_at (fst(s p)) m r=a) /\
 (a<>0 -> CsrPathIqReserved.serial env s j k r a \/ if fast st a then
    StqFastUnique.reserved s j a /\
    (forall c, In c live_producers -> StqDataMerge.hit st a c=true ->
       StqFastHistory.winner s j (Nat.pred k) a c)
  else forall q,(j<=q<Nat.pred k)%nat -> Protection.discipline s (S q) \/
    ArbProducer.quiet (fst(s q)) a \/ distinct (fst(s q)) a).
Theorem account init env s k x :
 DutTrace.legal init env s k -> DutTrace.signal (env k) reset_n_id 1 1 ->
 let h:=CsrNormalHistory.last s k in let old:=fst(s k) in
 CsrPathWindow.live s h k -> CsrPathLink.unflushed s h k -> bitSlice x 15 20<>0 ->
 Priority.event (env k) (env(S k)) old O -> provenance env s k old x -> versioned env s (cycle s k) k old x.
Proof.
 intros L U h old V W N Ev [Y P].
 assert (B:0<bitSlice x 15 20<32) by (pose proof (bitSlice_bounds 15 20 x) as A;change (0<=bitSlice x 15 20<32) in A;lia).
 assert (A:arch old x=StqDataArch.tag_at old (bitSlice x 15 20)).
 { unfold arch. now rewrite (proj2 (Z.eqb_neq _ _) N). }
 split.
 - intros t m b p D M.
   destruct Y as [Plain|Y].
   { rewrite A. exact (PipelineVersion.read init env s k O _ p m L Ev ltac:(lia) Plain B
       (ex_intro _ t (ex_intro _ b (conj D M)))). }
   destruct (Y t m b p D M) as [R|R];[|exact R].
   pose proof (proj1 (proj1 D)) as T. pose proof (proj1 M) as Z. rewrite A.
   assert (A0:CsrPathIqOrdered.retired s k O).
   { destruct (Frame.at_edge _ _ _ _ L) as [d H]. split;[lia|exact (proj1 (proj2 (RobSpan.spec _ _ H) O) (proj2 (proj2 Ev)))]. }
   assert (W0:CsrPathIqVersionWriter.writer env s k O p m) by (exists t,b;exact (conj D M)).
   exact (CsrPathIqVersion.sound _ _ _ _ O _ p m L U ltac:(lia) B ltac:(lia)
      (CsrPathIqDependency.resolve _ _ _ _ _ _ _ _ L A0 W0 ltac:(lia) B R)).
 - intro G. destruct (P G) as [Z|Z].
   + rewrite A in G,Z |- *. destruct (CsrPathIqReserved.secure _ _ _ _ _ _ L U V W B G Z) as [Fast H].
     change (fast (fst(s(cycle s k))) (StqDataArch.tag_at old (bitSlice x 15 20))=false) in Fast.
     rewrite Fast. intros q Q. right. exact (H q Q).
   + destruct (fast _ _);[exact Z|]. intros q Q.
     destruct (Z _ Q) as [D|D];[|exact D]. left. rewrite A in G |- *.
     exact (stable _ _ _ _ h _ q L U V W B Q D G).
Qed.
End CsrPathIqVersionCsr.
