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
From Huma Require Import HumaDutPrfEdge HumaDutPrfBlock0 HumaDutPrfBlock1 HumaDutPrfBlock2 HumaDutPrfBlock3.
Import PrfEdge.
Module PrfUpdate.
Definition rows := ((PrfBlock0.rows ++ PrfBlock1.rows) ++ (PrfBlock2.rows ++ PrfBlock3.rows))%list.
Lemma checked : Forall PrfEdge.certified rows.
Proof.
  unfold rows. rewrite !Forall_app.
  exact (conj (conj PrfBlock0.checked PrfBlock1.checked) (conj PrfBlock2.checked PrfBlock3.checked)).
Qed.
Lemma layout st : PrfBank.contents st = map (old st) rows.
Proof.
  unfold PrfBank.contents,rows. rewrite !map_app,PrfBlock0.layout,PrfBlock1.layout,
    PrfBlock2.layout,PrfBlock3.layout. reflexivity.
Qed.
Local Opaque rows.
Definition read prev a :=
  if a =? 0 then 0 else nth (Z.to_nat a) (map (update prev) rows) 0.
Definition result prev i := read prev (Prf.preg prev i).
Lemma contents st after :
  timing st after -> PrfBank.contents after = map (update st) rows.
Proof.
  intro T. rewrite layout. apply map_ext_in. intros r I.
  apply (advance _ _ _ T (proj1 (Forall_forall _ _) checked _ I)).
Qed.
Theorem on_trace start env snapshots j :
  DutTrace.legal start env snapshots (S j) -> DutTrace.signal (env j) reset_n_id 1 1 ->
  let prev := fst (snapshots j) in let st := fst (snapshots (S j)) in
  forall i, Prf.result prev st i = result prev i.
Proof.
  intros L R prev st i. unfold Prf.result,PrfBank.architectural,PrfBank.read.
  rewrite (contents prev st (running _ _ _ _ L R)). reflexivity.
Qed.
End PrfUpdate.
