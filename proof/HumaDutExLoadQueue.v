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
From Huma Require Import HumaDutExLoadBank HumaDutExLoadPort HumaDutExLoadResponse HumaDutExLoadPackets.
Import ExLoadPort ExLoadResponse.
Module ExLoadQueue.
Record lane := Queue { bank : port; sel : link; live_in : link; first : link;
  other : link; immediate : link; ready : tap }.
Definition lanes := [
  (Queue (Port (L 95513 486 192) (L 95682 487 228) (L 95683 493 67) (L 95532 579 579) (L 95533 584 847) (L 95534 586 111) (L 362284 0 122) (L 362285 0 123))
    (L 95531 105 490) (L 94368 96 82) (L 245616 855 765) (L 282680 484 38) (L 245611 855 760) (t (L 245612 855 761) 4 3));
  (Queue (Port (L 95511 486 194) (L 95641 488 1) (L 95642 494 3) (L 95526 579 578) (L 95527 584 846) (L 95529 586 110) (L 362282 0 120) (L 362283 0 121))
    (L 95525 105 423) (L 94366 96 81) (L 245615 855 764) (L 282700 484 39) (L 245610 855 759) (t (L 245612 855 761) 4 2));
  (Queue (Port (L 95509 486 196) (L 95599 489 1) (L 95600 496 3) (L 95521 579 577) (L 95522 584 845) (L 95523 586 109) (L 362280 0 118) (L 362281 0 119))
    (L 95520 105 357) (L 94364 96 80) (L 245614 855 763) (L 282717 484 40) (L 245609 855 758) (t (L 245612 855 761) 4 1));
  (Queue (Port (L 95507 486 198) (L 95556 490 1) (L 95557 498 3) (L 95516 579 576) (L 95517 584 844) (L 95518 586 108) (L 362278 0 116) (L 362279 0 117))
    (L 95515 105 290) (L 94362 96 79) (L 245613 855 762) (L 282736 484 41) (L 245608 855 757) (t (L 245612 855 761) 4 0))].
Definition valid q p :=
  wired (bank q) /\ atwidth (live_in q) 1 /\ atwidth (first q) 6 /\ atwidth (other q) 6 /\
  atwidth (immediate q) 32 /\ proper 1 (ready q) /\
  drives (addr (bank q)) 6 (VExprCond (op (live_in q)) (op (first q)) (op (other q))) /\
  drives (sel q) 1 (la (op (live_in q)) (tap_expr 1 (ready q))) /\
  drives (reply p) 32 (VExprCond (op (sel q)) (op (immediate q)) (op (outer (bank q)))).
Definition address st q := if flag st (id (live_in q)) then word st (id (first q)) else word st (id (other q)).
Definition take st q := flag st (id (live_in q)) && (pick st 1 (ready q) =? 1).
Definition response st q :=
  if take st q then word st (id (immediate q)) else ExLoadBank.read st (address st q).
Lemma checks : Forall2 valid lanes (map fst ExLoadPackets.packets).
Proof. do 4 (apply Forall2_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Lemma read d st q p : observed d st -> routed d st -> valid q p ->
  word st (id (reply p)) = response st q.
Proof.
  intros H U (W & G & I & J & D & P & A & F & E).
  pose proof (tap_bit _ _ H _ _ _ G) as X.
  pose proof (LoadLogic.mux _ _ H _ _ _ 6 _ _ _ _ _ _ A ltac:(lia) X
    (PhysicalPc.get _ _ H _ _ _ _ I) (PhysicalPc.get _ _ H _ _ _ _ J)) as M.
  pose proof (access d st H _ _ W U (proj1 M) (proj2 M)) as Y.
  fold (address st q) in Y.
  destruct (good_tap _ _ H 1 _ ltac:(lia) P) as [B V].
  assert (R:ev d st (tap_expr 1 (ready q)) = value 1 (Z.b2z (pick st 1 (ready q) =? 1))).
  { rewrite V. destruct (bool1 _ B) as [b ->]. destruct b;reflexivity. }
  pose proof (logical _ _ H _ _ _ _ _ F X R) as T.
  destruct W as (_ & _ & _ & _ & O & _).
  unfold response. rewrite <- Y.
  exact (conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) E T
    (PhysicalPc.get _ _ H _ _ _ _ D) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ O))).
Qed.
Theorem on_trace start env snapshots j : DutTrace.legal start env snapshots j ->
  let st := fst (snapshots j) in
  Forall2 (fun q p => word st (id (reply p)) = response st q) lanes (map fst ExLoadPackets.packets).
Proof.
  intros L st. destruct (ExLoadMux.frame _ _ _ _ L) as [d [H R]].
  pose proof checks as C. induction C;constructor;[eapply read;eassumption|assumption].
Qed.
End ExLoadQueue.
