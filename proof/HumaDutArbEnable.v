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
From Huma Require Import HumaDutArbGate HumaDutArbMarks HumaDutArbMerge.
Import ArbMarks.
Module ArbEnable.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma marks a cs ps :
  0<=a<128 -> Forall valid cs -> chain a cs ps ->
  Forall2 (mark d st 1) (map (fun p => op (gate p)) ps) (map (Arb.hit st a) cs).
Proof.
  intros A V. revert ps. induction V as [|c cs C V IH];intros [|p ps] T;try contradiction.
  - constructor.
  - destruct T as [S [_ R]]. constructor;[|exact (IH ps R)].
    exact (one d st (op (gate p)) (Arb.hit st a c) (ArbGate.gate_value d st H a c p A C S)).
Qed.
Lemma tree es bs :
  Forall2 (mark d st 1) es bs -> List.length bs = 18%nat ->
  mark d st 18 (Arb.packed es) (fold_right orb false bs).
Proof.
  intros T. do 18 (destruct T as [|? ? ? ? ? T];[discriminate|]).
  destruct T;[|discriminate]. intros _. unfold Arb.packed,Select.tree.
  cbn [fold_right]. rewrite orb_false_r.
  lazymatch goal with |- mark _ _ _ ?e ?r =>
    let rec build x := lazymatch x with
    | join ?m ?n ?u ?v =>
      let w:=eval compute in (m-n) in let a:=build u in let b:=build v in
      constr:(pair d st w n u v _ _ ltac:(lia) ltac:(lia) a b)
    | _ => match goal with K: mark _ _ 1 x _ |- _ => constr:(K) end
    end in
    let D:=build e in let T:=type of D in
    lazymatch T with mark _ _ _ _ ?b =>
      replace r with b by (rewrite !orb_assoc;reflexivity); exact D end
  end.
Qed.
Lemma fold cs a :
  fold_right orb false (map (Arb.hit st a) cs) = existsb (Arb.hit st a) cs.
Proof. induction cs;[reflexivity|]. cbn [map fold_right existsb]. now rewrite IHcs. Qed.
Lemma enable_value a r ps :
  0<=a<128 -> wiring a r ps -> flag st (id (enable r)) = existsb (Arb.hit st a) ports.
Proof.
  intros A [D [_ T]]. destruct (tree _ _ (marks _ _ _ A checked T) ltac:(rewrite length_map;reflexivity))
    as [z [V [Z0 R]]].
  rewrite fold in R. rewrite <- R. apply (ReadRoute.bit_value d st).
  apply (compute _ _ H _ _ _ _ _ _ D).
  unfold enabled,ev,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st). rewrite V.
  change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (negb (z mod 2^18 =? 0))))) =
    value 1 (Z.b2z (negb (z =? 0)))).
  rewrite (Z.mod_small _ _ Z0). destruct (z =? 0);reflexivity.
Qed.
Theorem exact_write a r ps :
  0<=a<128 -> PrfEdge.certified r -> wiring a r ps ->
  PrfHistory.port r st = Arb.write st a.
Proof.
  intros A C T. unfold PrfHistory.port,Arb.write.
  rewrite (enable_value _ _ _ A T),(ArbMerge.data_value _ _ H _ _ _ A C T). reflexivity.
Qed.
End Circuit.
End ArbEnable.
