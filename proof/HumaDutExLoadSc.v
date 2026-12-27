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
From Huma Require Import HumaDutExLoadMux HumaDutExLoadResponse HumaDutExLoadPackets.
Import ExLoadMux ExLoadResponse.
Module ExLoadSc.
Definition key p := t (entry p) 166 87.
Definition valid p :=
  proper 32 (key p) /\ exists x y,
  drives x 1 (VExprBinOp VBinEq (node 247234) (tap_expr 32 (key p))) /\
  drives y 1 (la (node 247236) (op x)) /\
  drives (reply p) 32 (VExprCond (op y) (RV.lit 32 0) (RV.lit 32 1)).
Definition successful st p := flag st 247236 && (word st 247234 =? pick st 32 (key p)).
Definition response st p := if successful st p then 0 else 1.
Lemma checks : Forall valid (map snd ExLoadPackets.packets).
Proof.
  apply Forall_cons;[split;[vm_compute;repeat constructor;discriminate|]|].
  { exists (L 95687 433 603),(L 95688 436 905);vm_compute;repeat split. }
  apply Forall_cons;[split;[vm_compute;repeat constructor;discriminate|]|].
  { exists (L 95647 433 611),(L 95648 436 912);vm_compute;repeat split. }
  apply Forall_cons;[split;[vm_compute;repeat constructor;discriminate|]|].
  { exists (L 95605 433 619),(L 95606 436 919);vm_compute;repeat split. }
  apply Forall_cons;[split;[vm_compute;repeat constructor;discriminate|]|].
  { exists (L 95562 433 627),(L 95564 436 926);vm_compute;repeat split. }
  constructor.
Qed.
Lemma read d st p : observed d st -> valid p -> word st (id (reply p)) = response st p.
Proof.
  intros H (P & x & y & X & Y & O).
  destruct (PhysicalPc.get _ _ H 247234 32 856 724 ltac:(vm_compute;auto)) as [A B].
  destruct (good_tap _ _ H 32 _ ltac:(lia) P) as [C D].
  assert (E : rd d st (id x) = value 1 (Z.b2z (word st 247234 =? pick st 32 (key p)))).
  { apply (compute _ _ H _ _ _ _ _ _ X).
    unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in D. change (ev d st (node 247234) = value 32 (word st 247234)) in B. unfold ev in B. rewrite B,D.
    change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z ((word st 247234 mod 2^32) =? (pick st 32 (key p) mod 2^32))))) =
            value 1 (Z.b2z (word st 247234 =? pick st 32 (key p)))).
    rewrite (Z.mod_small _ _ A),(Z.mod_small _ _ C).
    destruct (word st 247234 =? pick st 32 (key p));reflexivity. }
  pose proof (logical _ _ H _ _ _ _ _ Y (tap_bit _ _ H 247236 856 726 ltac:(vm_compute;auto)) E) as F.
  exact (conditional _ _ H _ 32 _ _ _ _ 0 1 ltac:(lia) O F
    ltac:(split; [lia|reflexivity]) ltac:(split; [lia|reflexivity])).
Qed.
Theorem on_trace start env snapshots j : DutTrace.legal start env snapshots j ->
  let st := fst (snapshots j) in
  Forall (fun p => word st (id (reply p)) = response st p) (map snd ExLoadPackets.packets).
Proof.
  intros L st. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  rewrite Forall_forall. intros p I. exact (read d st p H (proj1 (Forall_forall _ _) checks p I)).
Qed.
End ExLoadSc.
