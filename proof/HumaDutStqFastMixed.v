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
Module StqFastMixed.
Import StqDataVersion StqFastHistory StqFastBits.
Definition granted (snapshots:nat->IFF) k a (v:nat*Z) :=
 a = snd v /\ a <> 0 /\ (k < fst v)%nat /\ active snapshots k (fst v) /\
 forall c, In c live_producers -> StqDataMerge.hit (fst (snapshots k)) a c = true ->
   winner snapshots k (fst v) a c.
Definition compatible (snapshots:nat->IFF) k a w :=
 let st := fst (snapshots k) in
 forall c, In c live_producers -> StqDataMerge.hit st a c = true ->
 safe snapshots k a w (StqDataMerge.read st 32 (x c)).
Definition coherent (snapshots:nat->IFF) k s w v :=
 let st:=fst (snapshots k) in let a:=StqDataPrf.tagno st (rf s) in
 if omit st s then snd v = 0
 else if fast st a then granted snapshots k a v /\ compatible snapshots k a w
 else StqDataMatchTag.same_tag snapshots k a v.
Lemma value start env snapshots k a v c :
 DutTrace.legal start env snapshots (fst v) -> granted snapshots k a v ->
 In c live_producers -> StqDataMerge.hit (fst (snapshots k)) a c = true ->
 StqDataMerge.read (fst (snapshots k)) 32 (x c) = fetch snapshots v.
Proof.
 intros L (E & NZ & B & R & C) I G.
 unfold fetch. rewrite <- E,(proj2 (Z.eqb_neq a 0) NZ).
 symmetry. exact (StqFastHistory.value _ _ _ _ _ _ _ L B R (C c I G) G).
Qed.
Theorem simultaneous start env snapshots k a w v :
 DutTrace.legal start env snapshots (fst v) -> 0<=w ->
 fast (fst (snapshots k)) a = true -> granted snapshots k a v ->
 (StqDataProducer.from_sources (fst (snapshots k)) a (ArbReplay.replay snapshots a k)
   mod 2^w = fetch snapshots v mod 2^w <-> compatible snapshots k a w).
Proof.
 intros L W F C. pose proof (proj1 (proj2 C)) as NZ.
 pose proof (StqDataTag.prefix _ _ _ _ k L ltac:(pose proof (proj1 (proj2 (proj2 C)));lia)) as P.
 assert (A:Forall (StqDataWitness.matches (fst (snapshots k)) a w (fetch snapshots v)) live_producers).
 { apply Forall_forall. intros c I G. now rewrite (value _ _ _ _ _ _ _ L C I G). }
 pose proof (StqDataWitness.all_hits _ _ _ _ _ W A) as B.
 fold (fast (fst (snapshots k)) a) in B. rewrite F in B.
 unfold StqDataProducer.from_sources. rewrite F,(StqDataWitness.low_or _ _ _ W),B.
 change (included w (StqFastLate.delayed snapshots k a) (fetch snapshots v) <-> compatible snapshots k a w).
 rewrite (exact_condition _ _ _ _ _ _ _ P NZ W).
 split.
 - intros S c I G. rewrite (value _ _ _ _ _ _ _ L C I G). exact S.
 - intro S. unfold fast in F. apply existsb_exists in F as (c & I & G).
   rewrite <- (value _ _ _ _ _ _ _ L C I G). exact (S _ I G).
Qed.
Theorem issue start env snapshots k s w v :
 DutTrace.legal start env snapshots k -> DutTrace.legal start env snapshots (fst v) ->
 0<=w -> coherent snapshots k s w v ->
 StqDataProducer.result snapshots k s mod 2^w = fetch snapshots v mod 2^w.
Proof.
 intros L P W. unfold coherent,StqDataProducer.result.
 set (st:=fst (snapshots k)). set (a:=StqDataPrf.tagno st (rf s)).
 destruct (omit st s).
 - intro E. unfold fetch. rewrite E. reflexivity.
 - destruct (fast st a) eqn:F.
   + intros [C G]. exact (proj2 (simultaneous _ _ _ _ _ _ _ P W F C) G).
   + intro C. unfold StqDataProducer.from_sources. rewrite F.
     now rewrite (StqDataMatchTag.replay _ _ _ _ _ _ L P C).
Qed.
Lemma old start env snapshots k s w v :
 DutTrace.legal start env snapshots (fst v) -> 0<=w ->
 StqFastWriter.coherent snapshots k s v -> coherent snapshots k s w v.
Proof.
 intros L W. unfold coherent,StqFastWriter.coherent.
 set (st:=fst (snapshots k)). set (a:=StqDataPrf.tagno st (rf s)).
 destruct (omit st s);[trivial|]. destruct (fast st a);[|trivial].
 intros [F G]. split;[exact G|].
 intros c I E. destruct G as (_ & NZ & B & _).
 pose proof (StqDataTag.prefix _ _ _ _ k L ltac:(lia)) as P.
 apply (proj1 (exact_condition _ _ _ _ _ _ _ P NZ W)).
 unfold included,StqFastLate.delayed. fold st. rewrite F.
 now rewrite Zmod_0_l,Z.lor_0_l by (apply Z.pow_nonzero;lia).
Qed.
End StqFastMixed.
