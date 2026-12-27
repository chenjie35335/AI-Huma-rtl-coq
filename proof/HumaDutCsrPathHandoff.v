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
Module CsrPathHandoff.
Import CsrPathPrf StqDataForward.
(* The source belongs to the architectural map before the only retiring
   slot. Its value is obtained from the forwarding winner or a PRF entry
   with no intervening write. No condition compares the two data buses. *)
Definition arch old x :=
 let r:=bitSlice x 15 20 in if r=?0 then 0 else StqDataArch.tag_at old r.
Lemma version old k x :
 CsrPathRs1.version old k O x=(Nat.pred k,arch old x) \/
 CsrPathRs1.version old k O x=(k,0) /\ arch old x=0.
Proof.
 unfold CsrPathRs1.version,arch. destruct (bitSlice x 15 20=?0).
 - right;split;reflexivity.
 - left;reflexivity.
Qed.
Definition accountable (s:nat->IFF) j k old x :=
 let st:=fst(s j) in let a:=tag st in
 if skip st then arch old x=0
 else a=arch old x /\
  if fast st a then
    StqFastUnique.reserved s j a /\
    (forall c, In c live_producers -> StqDataMerge.hit st a c=true ->
       StqFastHistory.winner s j (Nat.pred k) a c)
  else forall q,(j<=q<Nat.pred k)%nat -> ArbProducer.quiet (fst(s q)) a.
Lemma separate init env s j k a :
 DutTrace.legal init env s j -> (0<j)%nat -> a<>0 ->
 flag (fst(s j)) PhysicalGuard.running=true ->
 fast (fst(s j)) a=true -> StqFastUnique.reserved s j a ->
 (forall c, In c live_producers -> StqDataMerge.hit (fst(s j)) a c=true ->
       StqFastHistory.winner s j k a c) ->
 late (fst(s j)) a=false.
Proof.
 intros L B N R F U G.
 unfold fast in F. apply existsb_exists in F as (c & I & H).
 destruct (StqFastUnique.current _ _ _ _ _ _ _ L (G c I H) H) as (l&r&T&V).
 destruct j as [|p];[lia|]. apply (proj2 (StqFastLate.driven _ _ _ _ _ L N R)).
 destruct (ArbResults.results _ _) as [|y ys] eqn:E;[reflexivity|].
 assert (Y:In y (ArbResults.results (fst(s p)) a)) by (rewrite E;now left).
 destruct (WbRobExclusive.from_lane _ _ _ _ _ Y) as (l'&r'&T'&V'&_).
 destruct (U p l' r' eq_refl T' V' (S p) l r ltac:(lia) T V). lia.
Qed.
Lemma coherent init env s j k old x :
 DutTrace.legal init env s k -> (0<j<Nat.pred k)%nat ->
 (forall q,(j<=q<k)%nat -> flag (fst(s q)) PhysicalGuard.running=true) ->
 accountable s j k old x ->
 CsrPathSource.coherent s j (CsrPathRs1.version old k O x).
Proof.
 intros L B R. unfold accountable,CsrPathSource.coherent.
 set (t:=fst(s j)). set (a:=tag t).
 destruct (version old k x) as [Z|[Z D]];rewrite Z;cbn [snd].
 2:{ destruct (skip t) eqn:Y;[auto|]. intros [E _]. unfold skip in Y.
     apply orb_false_iff in Y as [_ Y]. apply Z.eqb_neq in Y. exfalso;exact (Y (eq_trans E D)). }
 destruct (skip t) eqn:Y;[trivial|]. intros [E A].
 assert (N:a<>0).
 { unfold skip in Y. apply orb_false_iff in Y as [_ Y]. now apply Z.eqb_neq. }
 destruct (fast t a) eqn:F.
 - destruct A as [U G]. split.
   + pose proof (separate init env s j (Nat.pred k) a
       (StqDataTag.prefix _ _ _ _ j L ltac:(lia)) (proj1 B) N (R j ltac:(lia)) F U G) as W.
     fold t in W. congruence.
   + apply Forall_forall. intros c I H.
     pose proof (StqFastHistory.value init env s j (Nat.pred k) a c
       (StqDataTag.prefix _ _ _ _ (Nat.pred k) L ltac:(lia)) (proj2 B)
       (fun q Q=>R q ltac:(lia)) (G c I H) H) as V.
     unfold StqDataVersion.fetch. cbn [fst snd]. rewrite <-E,(proj2 (Z.eqb_neq _ _) N),V. reflexivity.
 - split;[exact E|]. split;[exact N|]. cbn [fst].
   intros n Q. rewrite Nat.min_l,Nat.max_r in Q by lia.
   destruct n as [|q];[lia|]. cbn [ArbHistory.event]. rewrite R by lia.
   apply ArbProducer.silent. apply A;lia.
Qed.
End CsrPathHandoff.
