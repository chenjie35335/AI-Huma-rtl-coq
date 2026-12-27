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
From Huma Require Import HumaDutStqDataMerge HumaDutStqDataLive
 HumaDutStqDataLate0 HumaDutStqDataLate1 HumaDutStqDataLate2
 HumaDutStqDataFast0 HumaDutStqDataFast1 HumaDutStqDataFast2 HumaDutStqDataIssue.
Import StqDataMerge.
Module StqDataForward.
Lemma layouts s : StqDataIssue.supported s ->
  exists ps qs, first s ps /\ second s live_producers qs /\ ps <> [] /\ qs <> [].
Proof.
  intros [<- | [<- | [<- | []]]].
  - exists pathsLate0,pathsFast0. split;[exact wireLate0|]. split;[exact wireFast0|]. split;discriminate.
  - exists pathsLate1,pathsFast1. split;[exact wireLate1|]. split;[exact wireFast1|]. split;discriminate.
  - exists pathsLate2,pathsFast2. split;[exact wireLate2|]. split;[exact wireFast2|]. split;discriminate.
Qed.
Definition late st k := existsb (Arb.hit st k) Arb.ports.
Definition fast st k := existsb (hit st k) live_producers.
Definition bypass st k := Z.lor (Arb.merge st k Arb.ports) (merged st k live_producers).
Lemma late_hit st k : existsb (hit st k) delayed = late st k.
Proof. unfold late,delayed. generalize Arb.ports. induction l as [|c cs IH];[reflexivity|].
  cbn [map existsb]. rewrite IH. reflexivity. Qed.
Lemma late_value st k : merged st k delayed = Arb.merge st k Arb.ports.
Proof. unfold merged,delayed,Arb.merge. rewrite map_map. reflexivity. Qed.
Section Run.
Variables d st:State.
Hypothesis H : observed d st.
Lemma tree27 es bs :
  Forall2 (mark d st 1) es bs -> List.length bs = 27%nat ->
  mark d st 27 (pack27 es) (fold_right orb false bs).
Proof.
  intros T. do 27 (destruct T as [|? ? ? ? ? T];[discriminate|]).
  destruct T;[|discriminate]. intros _. unfold pack27,Select.tree.
  cbn [fold_right]. rewrite orb_false_r.
  lazymatch goal with |- mark _ _ _ ?e ?r =>
    let rec build x := lazymatch x with
    | join ?m ?n ?u ?v =>
      let w:=eval compute in (m-n) in let a:=build u in let b:=build v in
      constr:(ArbMarks.pair d st w n u v _ _ ltac:(lia) ltac:(lia) a b)
    | _ => match goal with K: mark _ _ 1 x _ |- _ => constr:(K) end
    end in
    let D:=build e in let T:=type of D in
    lazymatch T with mark _ _ _ _ ?b =>
      replace r with b by (rewrite !orb_assoc;reflexivity); exact D end
  end.
Qed.
Lemma reduce n e p b :
  mark d st n e b -> Stq.drives p 1 (VExprUniOp VUniOr e) -> flag_of st p = b.
Proof.
  intros [z [V [Z0 R]]] D. rewrite <- R. apply (ReadRoute.bit_value d st).
  apply (compute _ _ H _ _ _ _ _ _ D).
  unfold ev,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st). rewrite V.
  change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (negb (z mod 2^n =? 0))))) =
    value 1 (Z.b2z (negb (z =? 0)))).
  rewrite (Z.mod_small _ _ Z0). destruct (z =? 0);reflexivity.
Qed.
Lemma as_word k x : good d st 32 (op k) x -> word st (id k) = x.
Proof.
  intros [_ E]. change (rd d st (id k) = value 32 x) in E.
  unfold rd,wfind,declfind in E. cbn [hpos] in E.
  destruct (haccessO d (id k));[|discriminate]. change (sfind (id k) st = value 32 x) in E. unfold word. now rewrite E.
Qed.
Lemma outputs s : StqDataIssue.supported s ->
  let k:=StqDataPrf.tagno st (rf s) in
  forward st s = (late st k || fast st k) /\ bypass_value st s = bypass st k.
Proof.
  intro T. destruct (layouts _ T) as (ps & qs & [E [P V]] & [F [Q W]] & N & M).
  destruct (StqDataIssue.checked _ T) as [_ [[A _] _]].
  pose proof (ArbEnable.tree d st _ _ (marks _ _ H _ _ _ A delayed_ok V)
    ltac:(rewrite length_map;reflexivity)) as D.
  pose proof (tree27 _ _ (marks _ _ H _ _ _ A live_ok W)
    ltac:(rewrite length_map;reflexivity)) as L.
  assert (Fold : forall cs k, fold_right orb false (map (hit st k) cs) = existsb (hit st k) cs).
  { intros cs k. induction cs as [|c cs IH];[reflexivity|]. cbn [map fold_right existsb]. now rewrite IH. }
  rewrite Fold in D,L. split.
  - unfold forward. rewrite (reduce _ _ _ _ D E),(reduce _ _ _ _ L F),late_hit. reflexivity.
  - pose proof (as_word _ _ (sum _ _ H _ _ _ A delayed_ok V N)) as X.
    pose proof (as_word _ _ (sum _ _ H _ _ _ A live_ok W M)) as Y.
    unfold bypass_value. rewrite P,Q,X,Y,late_value. reflexivity.
Qed.
End Run.
End StqDataForward.
