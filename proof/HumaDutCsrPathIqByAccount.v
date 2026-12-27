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
Module CsrPathIqByAccount.
Import CsrPathPrf StqDataForward CsrPathHandoff StqFastTypeQBDVersion StqFastTypeQBDSample.
Definition distinct st a:= StateNextLocal.issuer st /\
 forall n, StateNextLocal.reserved st n -> WbRobRetained.recorded_tag st n <> a.
Lemma quiet init env s q a : DutTrace.legal init env s q -> a<>0 ->
 distinct (fst(s q)) a -> ArbProducer.quiet (fst(s q)) a.
Proof.
 intros L N [I D]. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 apply (proj2 (ArbResults.quiet _ _ _ H)).
 destruct (ArbResults.results (fst(s q)) a) as [|z zs] eqn:E;[reflexivity|].
 destruct (StateNextProducer.origin _ _ _ _ _ z L N ltac:(rewrite E;now left)) as (n&P).
 destruct (I _ _ _ P N) as (W&R&T). exfalso. refine (D n _ T).
 exact (conj (conj (StateNextProducer.bound _ _ _ _ P) (conj W R)) (fun C=>N (eq_trans (eq_sym T) C))).
Qed.
Definition versioned env s j k old x :=
 let r:=bitSlice x 15 20 in let a:=arch old x in let st:=fst(s j) in
 (forall t m b p,WbRobNonzero.allocated_lane s k (RobPhysical.index old O) t m ->
    sampling env s (S t) m b p -> read_at (fst(s p)) m r=a) /\
 (a<>0 -> if fast st a then
    StqFastUnique.reserved s j a /\
    (forall c, In c live_producers -> StqDataMerge.hit st a c=true ->
       StqFastHistory.winner s j (Nat.pred k) a c)
  else forall q,(j<=q<Nat.pred k)%nat -> ArbProducer.quiet (fst(s q)) a \/ distinct (fst(s q)) a).
Lemma resolve init env s j k old x :
 DutTrace.legal init env s k -> CsrPathIqByRetire.physical env s k old O x (fst(s j)) ->
 versioned env s j k old x -> accountable s j k old x.
Proof.
 intros L [E (t&m&b&p&A&W&T)] [V P].
 pose proof (eq_trans T (V _ _ _ _ A W)) as Y.
 unfold accountable,skip. rewrite E,Y. cbn [orb]. destruct (arch old x=?0) eqn:Z;[now apply Z.eqb_eq|].
 split;[reflexivity|]. apply Z.eqb_neq in Z. specialize (P Z).
 destruct (fast _ _);[exact P|]. intros q Q. destruct (P q Q) as [X|X];[exact X|].
 exact (quiet _ _ _ _ _ (StqDataTag.prefix _ _ _ _ q L ltac:(lia)) Z X).
Qed.
End CsrPathIqByAccount.
