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
From Huma Require Import HumaDutStqPack HumaDutExLoadRob HumaDutExLoadSteps HumaDutExLoadFlops.
Module ExLoadOrder.
Import StqPack ExLoadRob ExLoadSteps.
(* Order is high to low priority. Dispatch 7 down to 0 can clear a
   recycled slot, then writeback ports 3 down to 0 supply reports. *)
Definition stages := [
  Stage (L 177043 457 135) (L 231899 843 545) (L 329517 843 581) (L 381442 8 846) (L 329518 843 618);
  Stage (L 177035 457 109) (L 231897 843 405) (L 329519 843 441) (L 381444 8 848) (L 329521 843 477);
  Stage (L 177028 457 83) (L 231895 843 297) (L 329522 843 333) (L 381445 8 849) (L 329523 843 369);
  Stage (L 177020 457 57) (L 231893 842 555) (L 329524 842 592) (L 381446 8 850) (L 329525 843 133);
  Stage (L 177012 457 31) (L 231891 842 444) (L 329526 842 481) (L 381447 8 851) (L 329527 842 518);
  Stage (L 177005 457 5) (L 231889 842 333) (L 329529 842 370) (L 381448 8 852) (L 329530 842 407);
  Stage (L 176997 455 274) (L 231887 842 222) (L 329531 842 259) (L 381449 8 853) (L 329533 842 296);
  Stage (L 176990 440 590) (L 231885 842 111) (L 329534 842 148) (L 381450 8 854) (L 329535 842 185);
  Stage (L 176945 516 224) (L 176989 842 0) (L 329536 842 37) (L 381451 8 855) (L 329538 842 74);
  Stage (L 176926 516 353) (L 176981 841 51) (L 329539 841 88) (L 381452 8 856) (L 329540 841 125);
  Stage (L 176907 516 482) (L 176973 840 207) (L 329541 840 246) (L 381453 8 857) (L 329542 841 14);
  Stage (L 176890 517 61) (L 176966 839 0) (L 329543 840 0) (L 381454 8 858) (L 329544 840 168)].
Lemma connected : wired stages.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma head : drives ExLoadFlops.image 13312
  (VExprCond (node 176959) (RV.lit 13312 0) (fallback stages)).
Proof. vm_compute;reflexivity. Qed.
Theorem on_trace startState env snapshots j :
  DutTrace.legal startState env snapshots j ->
  let st := fst (snapshots j) in
  word st (id ExLoadFlops.image) =
  match last st stages with Some x => x | None => pack st array end.
Proof.
  intro L. destruct (ExLoadMux.frame _ _ _ _ L) as [d [H U]].
  exact (final _ _ H U _ connected head).
Qed.
End ExLoadOrder.
