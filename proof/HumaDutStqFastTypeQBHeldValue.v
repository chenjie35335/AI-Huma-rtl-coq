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
From Huma Require Import HumaDutStqDataPrf HumaDutStqDataSelect HumaDutReadZero
  HumaDutArb HumaDutArbGate HumaDutArbMerge HumaDutArbMarks HumaDutArbEnable.
Import ReadZero Arb StqDataSelect.
From Huma Require Import HumaDutStqDataPath HumaDutReadRoute.
Import StqDataPath ArbMarks.
From Huma Require Import HumaDutStqDataStage HumaDutStqDataSource HumaDutStqDataForward HumaDutStqDataMerge HumaDutStqDataIssue
 HumaDutStqDataLive HumaDutStqDataProducer HumaDutStqDataResolve HumaDutArbReplay.
Import StqDataMerge StqDataForward.
From Huma Require Import HumaDutArbHistory HumaDutPrf HumaDutPrfBank HumaDutStqDataWitness.
From Huma Require Import HumaDutArbInteger HumaDutArbResults HumaDutArbExec HumaDutArbIssue
  HumaDutWbRob HumaDutWbRobPacket HumaDutWbRobExclusive HumaDutWbRobReply
  HumaDutStqDataTag HumaDutStqDataMatchTag HumaDutStqDataVersion.
Import LoadLogic.
From Huma Require Import HumaDutStqFastLate HumaDutStqFastBits
 HumaDutStqFastWriter HumaDutStqFastHistory.

From Huma Require Import HumaDutStqFastTypeQBFwdTime HumaDutStqFastTypeQBHeldTime.
From Huma Require Import HumaDutStqFastTypeQBHeldWideTime.
Module StqFastTypeQBHeldValue.
Import StqDataVersion StqFastHistory StqFastBits StqFastTypeQBHeldTime.
Theorem result_all init env s k p w v :
 DutTrace.legal init env s (fst v) -> 0<=w -> (k<fst v)%nat ->
 active s k (fst v) -> ready env s k (fst v) ->
 StqDataPrf.tagno (fst(s k)) (rf p)=snd v -> omit (fst(s k)) p=(snd v=?0) ->
 (snd v<>0 -> once s k (snd v) (fst v) /\ StqFastTypeQBHeldWideTime.pressure s k (snd v) (fst v)) ->
 StqDataProducer.result s k p mod 2^w=fetch s v mod 2^w.
Proof.
 intros L W K A R X Y C. unfold StqDataProducer.result. cbv zeta. rewrite X,Y.
 destruct (snd v=?0) eqn:N;[unfold fetch;rewrite N;reflexivity|].
 apply Z.eqb_neq in N. destruct (C N) as [U D].
 pose proof (StqDataTag.prefix _ _ _ _ k L ltac:(lia)) as P.
 destruct (fast (fst(s k)) (snd v)) eqn:F.
 - assert (B:Forall (StqDataWitness.matches (fst(s k)) (snd v) w (fetch s v)) live_producers).
   { apply Forall_forall. intros c I G. unfold fetch. rewrite (proj2 (Z.eqb_neq _ _) N).
     rewrite (StqFastTypeQBHeldWideTime.replay _ _ _ _ _ _ _ L N R A K U D I G). reflexivity. }
   pose proof (StqDataWitness.all_hits _ _ _ _ _ W B) as T.
   fold (fast (fst(s k)) (snd v)) in T. rewrite F in T.
   unfold StqDataProducer.from_sources. rewrite F,(StqDataWitness.low_or _ _ _ W),T.
   change (included w (StqFastLate.delayed s k (snd v)) (fetch s v)).
   apply (proj2 (exact_condition _ _ _ _ _ _ _ P N W)).
   intros m l r E _ M G. exfalso.
   exact (proj2 U F m E (StqFastTypeQBFwdTime.origin _ _ _ _ _ _ _
     (StqDataTag.prefix _ _ _ _ m L ltac:(lia)) N M G)).
 - unfold StqDataProducer.from_sources. rewrite F.
   rewrite (StqDataMatchTag.replay _ _ _ _ _ v P L);[reflexivity|].
   exact (conj eq_refl (conj N (StqFastTypeQBFwdTime.stable _ _ _ _ _ _
      L K N A (miss _ _ _ _ U F) F))).
Qed.

Theorem result init env s k p w v :
 DutTrace.legal init env s (fst v) -> 0<=w -> (k<fst v)%nat ->
 active s k (fst v) -> ready env s k (fst v) ->
 StqDataPrf.tagno (fst(s k)) (rf p)=snd v -> omit (fst(s k)) p=(snd v=?0) ->
 (snd v<>0 -> once s k (snd v) (fst v) /\ completion s k (snd v) (fst v)) ->
 StqDataProducer.result s k p mod 2^w=fetch s v mod 2^w.
Proof.
 intros L W K A R X Y C.
 refine (result_all _ _ _ _ _ _ _ L W K A R X Y _).
 intro Z. destruct (C Z) as [P Q]. exact (conj P (StqFastTypeQBHeldWideTime.prior _ _ _ _ Q)).
Qed.
End StqFastTypeQBHeldValue.
