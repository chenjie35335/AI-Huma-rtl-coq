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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextHistory HumaDutStateNextRefine.
Module StateNextRat.
Import StateNextPlan StateNextStep StateNextHistory StateNextRefine.
Definition destination c := let x := PrfPort.tag c in Tap (id x) 7 None (ReadZero.page x) (idx x).
Definition bundle r := Tap 281032 231 (Some (7*r)) 358 352.
Definition rename prev r := pick prev 7 (bundle r).
Definition wires := map (fun y => (destination (snd y),bundle (regno (fst y)))) paths.
Fixpoint check (ws:list (tap*tap)) := match ws with nil=> True | (x,y)::tl => Capture.ff 7 x y /\ check tl end.
Lemma sound ws : check ws -> Forall (fun x=>Capture.ff 7 (fst x) (snd x)) ws.
Proof. induction ws as [|[x y] ws IH];[constructor|intros [A B];constructor;[exact A|exact (IH B)]]. Qed.
Lemma checked : Forall (fun x => Capture.ff 7 (fst x) (snd x)) wires.
Proof. apply sound. vm_compute;repeat constructor;discriminate. Qed.

Lemma physical_next start env snapshots j y :
  DutTrace.legal start env snapshots (S j) -> In y paths ->
  physical (fst (snapshots (S j))) (snd y) = rename (fst (snapshots j)) (regno (fst y)).
Proof.
  intros L I. destruct (DutEdge.at_edge _ _ _ _ L) as [d [D U]].
  assert (W : In (destination (snd y),bundle (regno (fst y))) wires).
  { exact (in_map (fun y => (destination (snd y),bundle (regno (fst y)))) _ _ I). }
  exact (Capture.capture _ _ _ D U 7 _ _ (proj1 (Forall_forall _ _) checked _ W)).
Qed.
End StateNextRat.
