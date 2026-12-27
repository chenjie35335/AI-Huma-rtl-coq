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
From Huma Require Import HumaDutArbIssue HumaDutUValue.
Module ArbExec.
Record route := Route { regtag:tap; result:link; sel:link; yes:tap; no:tap }.
Definition direct_tap k p n w := Tap k w None p n.
Definition packed k p n o := Tap k 193 (Some o) p n.
Definition bypass := direct_tap 57202 378 18 32.
Definition routes := [
  Route (direct_tap 282509 502 934 7) (L 282510 621 717) (L 95512 298 1091)
    (direct_tap 95675 620 627 32) (direct_tap 282502 451 188 32);
  Route (direct_tap 282533 503 38 7) (L 282534 621 716) (L 95510 298 1090)
    (direct_tap 95634 620 626 32) (direct_tap 282527 451 189 32);
  Route (direct_tap 282559 503 177 7) (L 282560 621 715) (L 95508 298 1089)
    (direct_tap 95592 620 625 32) (direct_tap 282552 451 190 32);
  Route (direct_tap 282585 503 316 7) (L 282586 621 714) (L 95506 298 1088)
    (direct_tap 95549 620 624 32) (direct_tap 282578 451 191 32);
  Route (packed 53237 378 16 146) (L 53454 380 143) (L 53453 301 179) bypass (packed 53237 378 16 160);
  Route (packed 53232 378 5 146) (L 53451 380 142) (L 53450 301 178) bypass (packed 53232 378 5 160);
  Route (packed 53226 379 187 146) (L 53447 381 171) (L 53446 301 177) bypass (packed 53226 379 187 160);
  Route (packed 53218 379 186 146) (L 53444 381 36) (L 53443 301 176) bypass (packed 53218 379 186 160);
  Route (packed 53210 379 185 146) (L 53440 380 779) (L 53439 301 175) bypass (packed 53210 379 185 160);
  Route (packed 53201 380 774 146) (L 53437 382 261) (L 53436 355 257) bypass (packed 53201 380 774 160)].
Definition linked (l:ArbIssue.lane) r :=
  let p := pos (fst l) in let k := result r in
  ArbBus.field ArbVectors.tags ((17-p)*7) 7 = Some (Some (regtag r)) /\
  ArbBus.field ArbVectors.values ((17-p)*32) 32 = Some (Some (direct_tap (id k) (page k) (idx k) 32)) /\
  proper 7 (regtag r) /\ proper 32 (yes r) /\ proper 32 (no r) /\
  atwidth (sel r) 1 /\ atwidth k 32 /\
  drives k 32 (VExprCond (op (sel r)) (tap_expr 32 (yes r)) (tap_expr 32 (no r))).
Lemma routes_checked : Forall2 linked ArbIssue.lanes routes.
Proof. do 10 (apply Forall2_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Definition value st r := if flag st (id (sel r)) then pick st 32 (yes r) else pick st 32 (no r).
Lemma path d st l r : observed d st -> linked l r ->
  word st (id (result r)) = value st r.
Proof.
  intros H (_ & _ & _ & Y & N & S & D & E).
  pose proof (LoadLogic.mux d st H _ _ _ 32 _ _ _ _ _ _ E ltac:(lia)
    (tap_bit _ _ H _ _ _ S) (good_tap _ _ H 32 _ ltac:(lia) Y)
    (good_tap _ _ H 32 _ ltac:(lia) N)) as M.
  exact (UValue.pin_value d st H _ _ _ _ D (proj2 M)).
Qed.

End ArbExec.
