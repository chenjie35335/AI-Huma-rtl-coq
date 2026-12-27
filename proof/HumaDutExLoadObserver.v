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
From Huma Require Import HumaDutExLoadMux.
Import ExLoadMux.
From Huma Require Import HumaDutExLoadArray HumaDutExLoadPort HumaDutExLoadMeta
  HumaDutExLoadResponse HumaDutExLoadQueue HumaDutExLoadFinal HumaDutExLoadWidth HumaStore.
Import ExLoadPort ExLoadArray ExLoadWidth.
Module ExLoadObserver.
Record path := Path { wb : ExLoadPort.port; history : report }.
Definition paths := [
  (Path (Port (L 95513 486 192) (L 95682 487 228) (L 95683 493 67) (L 95684 493 68) (L 95685 501 156) (L 95686 501 765) (L 362298 0 136) (L 362299 0 137))
    (Report (Port (L 95513 486 192) (L 176953 487 230) (L 176954 494 1) (L 176940 494 0) (L 176941 501 157) (L 176942 501 766) (L 364150 0 1828) (L 364151 0 1829))
      (L 329551 502 511) (L 329550 502 510) (L 381455 8 859) (L 329549 503 35)));
  (Path (Port (L 95511 486 194) (L 95641 488 1) (L 95642 494 3) (L 95643 495 0) (L 95644 501 159) (L 95645 501 769) (L 362294 0 132) (L 362295 0 133))
    (Report (Port (L 95511 486 194) (L 176934 488 3) (L 176935 496 1) (L 176920 496 0) (L 176922 501 160) (L 176923 501 770) (L 364146 0 1824) (L 364147 0 1825))
      (L 329556 502 526) (L 329555 502 525) (L 381456 8 860) (L 329554 503 174)));
  (Path (Port (L 95509 486 196) (L 95599 489 1) (L 95600 496 3) (L 95601 497 0) (L 95602 501 162) (L 95603 501 773) (L 362290 0 128) (L 362291 0 129))
    (Report (Port (L 95509 486 196) (L 176914 489 3) (L 176915 498 1) (L 176902 498 0) (L 176903 501 163) (L 176904 501 774) (L 364142 0 1820) (L 364143 0 1821))
      (L 329562 502 541) (L 329561 502 540) (L 381457 8 861) (L 329560 503 313)));
  (Path (Port (L 95507 486 198) (L 95556 490 1) (L 95557 498 3) (L 95558 499 0) (L 95559 501 165) (L 95560 501 777) (L 362286 0 124) (L 362287 0 125))
    (Report (Port (L 95507 486 198) (L 176897 490 3) (L 176898 500 1) (L 176884 500 0) (L 176885 501 167) (L 176886 501 779) (L 364138 0 1816) (L 364139 0 1817))
      (L 329567 502 557) (L 329566 502 556) (L 381458 8 862) (L 329565 503 581)))].
Definition lane := (ExLoadResponse.packet * ExLoadResponse.packet * ExLoadQueue.lane)%type.
Definition linked (s:lane) x :=
  let q := snd s in let p := fst (fst s) in
  ExLoadQueue.valid q p /\
  ExLoadMeta.wired (wb x) /\ ExLoadMeta.wired (observed_entry (history x)) /\
  ExLoadWidth.valid (history x) /\
  addr (wb x) = addr (ExLoadQueue.bank q) /\
  addr (observed_entry (history x)) = addr (ExLoadQueue.bank q) /\
  outer (wb x) = ExLoadResponse.entry p.
Lemma checks : Forall2 linked ExLoadFinal.sources paths.
Proof. do 4 (apply Forall2_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Definition metadata st (s:lane) x :=
  let a := ExLoadQueue.address st (snd s) in
  let t := history x in
  0 <= a < 64 /\
  word st (id (ExLoadResponse.entry (fst (fst s)))) = item st a /\
  word st (id (entry t)) = item st a /\
  paddr st t = word st (base a + 9) mod 2^32 /\
  vaddr st t = word st (base a + 21) mod 2^32 /\
  width st t = HumaStore.width (word st (base a + 4) mod 4).
Local Opaque item base.
Lemma extract d st (s:lane) x : observed d st -> routed d st ->
  linked s x -> metadata st s x.
Proof.
  intros H U [(_ & G & I & J & _ & _ & A & _) [W [O [T [B [C D]]]]]].
  pose proof (LoadLogic.mux _ _ H _ _ _ 6 _ _ _ _ _ _ A ltac:(lia)
    (tap_bit _ _ H _ _ _ G) (PhysicalPc.get _ _ H _ _ _ _ I)
    (PhysicalPc.get _ _ H _ _ _ _ J)) as M.
  set (a := ExLoadQueue.address st (snd s)).
  assert (L:0 <= a < 64) by exact (proj1 M).
  assert (V:rd d st (id (addr (ExLoadQueue.bank (snd s)))) = value 6 a) by exact (proj2 M).
  pose proof (ExLoadMeta.access _ _ H _ a W U L ltac:(now rewrite B)) as X.
  pose proof (ExLoadMeta.access _ _ H _ a O U L ltac:(now rewrite C)) as Y.
  rewrite D in X. change (word st (id (entry (history x))) = item st a) in Y.
  unfold metadata. fold a. split;[exact L|]. split;[exact X|]. split;[exact Y|].
  pose proof (fields _ L) as F. unfold layout in F. rewrite !andb_true_iff in F.
  destruct F as [[[[[_ Fun] Virt] _] Phys] _].
  rewrite (width_path _ _ H U _ T). unfold sizecode,paddr,vaddr,field.
  cbn [pick offset key t]. rewrite Y.
  split;[exact (field_value st _ _ _ _ 32 L Phys ltac:(lia) ltac:(lia))|].
  split;[exact (field_value st _ _ _ _ 32 L Virt ltac:(lia) ltac:(lia))|].
  f_equal. exact (field_value st _ _ _ _ 2 L Fun ltac:(lia) ltac:(lia)).
Qed.
Theorem on_trace start env snapshots j :
  DutTrace.legal start env snapshots j ->
  Forall2 (metadata (fst (snapshots j))) ExLoadFinal.sources paths.
Proof.
  intro L. destruct (ExLoadMux.frame _ _ _ _ L) as [d [H U]].
  pose proof checks as C. induction C;constructor;[eapply extract;eassumption|assumption].
Qed.
End ExLoadObserver.
