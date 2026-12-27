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

From Huma Require Import HumaDutCsrNormalAlias HumaDutCsrNormalMasks HumaDutCsrNormalAligned HumaDutCsrNormalBitMatch HumaDutCsrNormalTrim HumaDutCsrPathHead HumaDutCsrPathDenied HumaDutCsrPathField HumaDutCsrNormalImmediate HumaDutCsrNormalOrigin HumaDutCsrPathCommand.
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
From Huma Require Import HumaDutCsrPathSource HumaDutCsrPathCommit HumaDutCsrPathTerminal
 HumaDutCsrNormalReadResult HumaDutCsrNormalMisaPolicy HumaDutRobDoneSpan HumaDutCsrNormalMisaLink.
Import CsrPathSource CsrPathCommand CsrNormalAligned CsrNormalReadResult.
From Huma Require Import HumaDutCsrPathPacket HumaDutCsrPathField HumaDutCsrNormalRead
 HumaDutCsrNormalReadBits HumaDutCsrNormalReadLink HumaDutCsrNormalMasked HumaDutCsrNormalLink
 HumaDutCsrNormalExecute HumaDutCsrNormalBank HumaDutCsrNormalPins HumaDutCsrNormalFinal.
Import Bus.
Local Open Scope Z_scope.
From Huma Require Import HumaDutCsrPathRoute HumaDutCsrPathZicsr.
Import CsrPathRoute CsrNormalReadBits.
Local Open Scope Z_scope.

From Huma Require Import HumaDutCsrPathBank HumaDutCsrPathWindow HumaDutCsrPathRequest HumaDutCsrPathHead HumaDutCsrPathDenied HumaDutTransactions.

From Huma Require Import HumaDutCsrPathLink HumaDutCsrPathAllocation.
From Huma Require Import HumaDutCsrPathClassHistory HumaDutCsrPathSerialLive HumaDutCsrPathProgress.
From Huma Require Import HumaDutCsrPathHandoff HumaDutCsrPathRowCsr HumaDutCsrPathRowHistory
 HumaDutCsrNormalHistory HumaDutCsrNormalBuffer.
From Huma Require Import HumaDutCsrPathGroupDone HumaDutRobDonePhysical.
From Huma Require Import HumaDutStatusOther HumaDutCsrPathBundle HumaDutCsrNormalFinal HumaDutCsrNormalStatus
 HumaDutCsrNormalImmediate HumaDutModeEvent HumaDutCsrNormalInject HumaDutRobFlags HumaDutLoadHistory.
From Huma Require Import HumaDutStatusShadow HumaDutTrapNextWrite HumaCsrChecker.
Module StatusRoute.
Import CsrPathRoute.
Definition same_bits old m :=
 Z.land (word old 235490) (TrapNextWrite.mask_val m)=Z.land (word old 323818) (TrapNextWrite.mask_val m).
Lemma neutral d old : observed d old -> CsrNormalFinal.hit old=true ->
 same_bits old (CsrReadonly.write old 0x300) -> word old 57382=word old 235490.
Proof.
 intros H G X.
 pose proof (gate_or d old H 57375 309 62 57281 57304 _ _ ltac:(vm_compute;reflexivity)
    (CsrNormalInject.gate d old H 57281 239 57280 942 0x300 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia))
    (CsrNormalInject.gate d old H 57304 250 57303 953 0x100 ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia))) as U.
 rewrite (StatusShadow.command d old H (eq_trans (ReadRoute.bit_value _ _ _ _ U) G)).
 set (m:=CsrReadonly.write old 0x300) in *.
 pose proof (proj1 (PhysicalPc.get d old H 235490 32 848 849 ltac:(vm_compute;auto))) as B.
 unfold TrapNextWrite.merge,band. rewrite !Z.mod_mod,<- !Z.land_ones by lia.
 rewrite <- !Z.land_assoc.
 assert (A:Z.land (Z.ones 32) (Z.land (TrapNextWrite.mask_val m) (Z.ones 32))=TrapNextWrite.mask_val m)
    by (destruct m;reflexivity).
 unfold same_bits in X. rewrite A,<-X,<-Z.land_lor_distr_r.
 match goal with |- Z.land _ ?mask=_ =>
   assert (Mask:mask=Z.ones 32) by (destruct m;reflexivity);rewrite Mask,Z.land_ones,Z.mod_small by lia end.
 reflexivity.
Qed.
(* No payload assumption is needed. Only a still-valid status command
   stranded across an older interrupted CSR can invalidate this path. *)
Definition retained_status s k old :=
 CsrNormalBuffer.valid old=true ->
 let h:=CsrNormalHistory.last s k in
 forall q,(h<q<k)%nat -> CsrPathLink.unflushed s h q ->
 CsrPathProgress.interrupted (fst(s q)) ->
 (word old 235494=0x300 -> same_bits old true) /\ (word old 235494=0x100 -> same_bits old false).
Definition unrelated (s:nat->IFF) k old i :=
 let x:=CsrPathRequest.instruction s k old i in
 LdEnable.trap old=false /\ RobFlags.kind old i=7 /\
 bitSlice x 20 32<>0x300 /\ bitSlice x 20 32<>0x100 /\ retained_status s k old.
Lemma unchanged init env s k :
 DutTrace.legal init env s (S k) ->
 let old:=fst(s k) in let st:=fst(s(S k)) in let i:=Slots.slot (env(S k)) in
 Priority.event (env k) (env(S k)) old i -> CsrIrq.arbitration old st ->
 (CsrIrq.taken old=false -> PhysicalChecker.matching old st i) ->
 unrelated s k old i -> LdEnable.trap old=false /\ CsrNormalFinal.check33 old st i.
Proof.
 intros L old st i E C M [No [K [N [Q Clean]]]].
 pose proof (proj1 (CsrPathHead.event _ _ _ _ _ L (proj1 (Slots.on_trace _ _ _ _ L)) E K)) as I.
 assert (U:CsrNormalFinal.ret old=false).
 { unfold CsrNormalFinal.ret,ModeEvent.mret,ModeEvent.sret. fold i in I. rewrite I in K. rewrite K,!andb_false_r. reflexivity. }
 set (x:=CsrPathRequest.instruction s k old i) in *.
 pose proof (proj1 (CsrPathClassHistory.decoded _ _ _ _ _ L E K)) as Cand.
 fold old i x in Cand.
 assert (Z:terminal st i && CsrNormalFinal.hit old=true -> same_bits old (CsrReadonly.write old 0x300)).
 { unfold CsrNormalFinal.hit,CsrNormalInject.writes.
   pose proof (CsrPathRoute.dut _ _ _ _ L E 0x300) as V.
   pose proof (CsrPathRoute.dut _ _ _ _ L E 0x100) as W.
   fold old st i in V,W. intro Hit. pose proof (proj1 (proj1 (andb_true_iff _ _) Hit)) as Term.
   rewrite andb_orb_distrib_r,V,W in Hit. rewrite Term,andb_true_l in V. rewrite V.
   destruct (grant old i) eqn:G;[|discriminate].
   assert (Valid:CsrNormalBuffer.valid old=true) by
     (unfold grant in G;rewrite !andb_true_iff in G;exact (proj2 (proj2 G))).
   destruct (CsrPathProgress.hazard _ _ _ _ (DutEdge.previous _ _ _ _ L)
     (CsrPathCommit.positive _ _ _ _ L E) Valid) as [Live|(q&Time&F&Irr)].
   2:{ destruct (Clean Valid q Time F Irr) as [D1 D2].
       rewrite !andb_true_l in Hit. rewrite andb_true_l. destruct (word old 235494=?0x300) eqn:D.
       - apply D1. now apply Z.eqb_eq.
       - apply D2. apply Z.eqb_eq. exact Hit. }
   pose proof (CsrPathAllocation.sound _ _ _ _ _ L E No
     (CsrPathClassHistory.routed _ _ _ _ _ L E (CsrPathSerialLive.issue _ _ _ _ _ L E (fun _ _=>Live)))) as Sound.
   fold old i x in Sound.
   destruct (CsrPathLink.live_grant _ _ _ _ L E G) as (_&_&B&Y).
   destruct (Sound K _ (conj B (or_introl (conj eq_refl Y)))) as (_&_&_&_&_&Addr).
   pose proof (CsrPathRoute.issued _ _ _ _ L E G) as J. fold old in J.
   rewrite <-J in Hit. change (CsrNormalIssue.address (CsrNormalSlotHistory.source s k)=bitSlice x 20 32) in Addr.
   rewrite Addr,(proj2 (Z.eqb_neq _ _) N),(proj2 (Z.eqb_neq _ _) Q) in Hit. discriminate. }
 split;[exact No|]. intro _X.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (DutEdge.at_edge _ _ _ _ L) as [p [P V]].
 pose proof (proj1 (CsrNormalFinal.captured p old P st V No)) as Prev.
 pose proof (StoreRetirement.active _ _ _ _ L E) as Active.
 pose proof (proj1 (CsrPathDenied.normal _ _ H _ Active C No)) as Acc.
 pose proof (LoadFetch.fetch _ _ _ _ L Active) as Fetch.
 pose proof (CsrPathRequest.retired _ _ _ _ L Active C M Acc) as Origin.
 rewrite Acc,Origin in Fetch. change (word st 209152=x) in Fetch.
 apply CsrPathRequest.code in Cand. rewrite <-Fetch in Cand.
 pose proof (CsrPathField.address _ _ H Cand Active Acc) as Addr.
 fold st in Addr. rewrite Fetch in Addr.
 rewrite (StatusOther.outside d st H ltac:(rewrite Addr;exact N) ltac:(rewrite Addr;exact Q)).
 unfold CsrPathField.kind in Cand. rename Cand into Y.
 assert (Mr:(0x30200073 =? word st 209152)=false).
 { apply Z.eqb_neq. intro F. rewrite <-F in Y. vm_compute in Y. intuition discriminate. }
 assert (Sr:(0x10200073 =? word st 209152)=false).
 { apply Z.eqb_neq. intro F. rewrite <-F in Y. vm_compute in Y. intuition discriminate. }
 unfold CsrNormalStatus.restore,CsrNormalFinal.expect,CsrNormalFinal.update.
 rewrite Mr,Sr,Prev,U. destruct (flag st 209125),(terminal st i);try reflexivity;
   destruct (CsrNormalFinal.hit old) eqn:B;try reflexivity;
   exact (neutral _ _ P B (Z eq_refl)).
Qed.
Theorem on_trace init env s k :
 DutTrace.legal init env s (S k) ->
 let old:=fst(s k) in let st:=fst(s(S k)) in let i:=Slots.slot (env(S k)) in
 Priority.event (env k) (env(S k)) old i -> CsrIrq.arbitration old st ->
 (CsrIrq.taken old=false -> PhysicalChecker.matching old st i) ->
 unrelated s k old i -> PhysicalEvent.passes st 33.
Proof.
 intros L old st i E C M R.
 destruct (unchanged _ _ _ _ L E C M R) as [N D].
 exact (CsrRoute.on_trace _ _ _ _ _ _ L pin33 ltac:(lia)
   (PhysicalCsr.transfer _ _ _ (CsrNormalFinal.status _ _ _ _ L
     (StoreRetirement.active _ _ _ _ L E) C N D))).
Qed.
Definition requirement env s k old st i n f :=
 CsrPathBundle.requirement env s k old st i n f \/
 (n=33%nat /\ unrelated s k old i).
Theorem reduce start env s k :
 DutTrace.legal start env s (S k) ->
 let old:=fst (s k) in let st:=fst (s (S k)) in let i:=Slots.slot (env (S k)) in
 Priority.event (env k) (env (S k)) old i -> CsrIrq.arbitration old st ->
 (CsrIrq.taken old=false -> PhysicalChecker.matching old st i) ->
 forall n f, requirement env s k old st i n f -> CsrPathBank.previous env s k old st i n f.
Proof.
 intros L old st i E C M n f [R|[-> R]].
 - exact (CsrPathBundle.reduce _ _ _ _ L E C M n f R).
 - destruct (unchanged _ _ _ _ L E C M R) as [A D].
   change (CsrNormalFinal.requirement (env k) old st i 33 f).
   unfold CsrNormalFinal.requirement. fold old in A. rewrite A. exact D.
Qed.
End StatusRoute.
