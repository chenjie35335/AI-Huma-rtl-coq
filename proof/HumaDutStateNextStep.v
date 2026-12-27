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
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase LatestVisibleWrite.
Import StateNextPlan.
Module StateNextStep.
Fixpoint newest (n:nat) := match n with O => [] | S i => i :: newest i end.
Definition event st r i :=
  if (source st i wen =? 1) && (source st i rd_addr =? r)
  then Some (source st i rd_data) else None.
Definition replay st r old n := latest (event st r) (fun x => x) old (newest n).

Section Cycle.
Variables d st:State.
Hypothesis H:observed d st.
Lemma slot c i : certified c -> (i < 8)%nat -> offset (src i c) = None ->
  good d st (width c) (node (key (src i c))) (source st i c).
Proof.
  intros [[W _] [N [P _]]] I O.
  assert (L : (i < List.length (sources c))%nat) by lia.
  assert (Inc : In (src i c) (sources c)) by (apply nth_In;exact L).
  pose proof (good_tap d st H _ _ W (proj1 (Forall_forall _ _) P _ Inc)) as A.
  unfold src in *. unfold tap_expr in A. rewrite O in A.
  unfold source. rewrite (nth_indep _ _ (pick st (width c) (Tap 0 1 None 0 0))) by now rewrite length_map.
  rewrite map_nth. exact A.
Qed.
Lemma ports i : (i<8)%nat ->
  good d st 1 (node (key (src i wen))) (source st i wen) /\
  good d st 5 (node (key (src i rd_addr))) (source st i rd_addr) /\
  good d st 32 (node (key (src i rd_data))) (source st i rd_data).
Proof.
  intro I. assert (P : offset (src i wen) = None /\ offset (src i rd_addr) = None /\ offset (src i rd_data) = None).
  { do 8 (destruct i; [repeat split|]). lia. }
  exact (conj (slot _ _ wen_checked I (proj1 P)) (conj (slot _ _ rd_addr_checked I (proj1 (proj2 P)))
    (slot _ _ rd_data_checked I (proj2 (proj2 P))))).
Qed.
Lemma step r init n l :
  0 < r < 32 -> (n<=8)%nat -> atwidth init 32 -> wired r init n l ->
  good d st 32 (op (top init l)) (replay st r (word st (id init)) n).
Proof.
  intros R. induction n as [|i IH] in l |- *; intros N I W; destruct l as [|a l];try contradiction.
  - exact (StateNextBase.tap32 d st H _ _ _ I).
  - destruct W as (C & X & M & W).
    destruct (ports i ltac:(lia)) as [[Y Yv] [[A Av] Data]].
    assert (Eq : PhysicalGuard.read d st (id (same a)) (source st i rd_addr =? r)).
    { apply (compute _ _ H _ _ _ _ _ _ C).
      unfold test,ev,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite Av.
      change (value 1 (Z.land ((Z.b2z (source st i rd_addr mod 2^5 =? r mod 2^5) mod 2) mod 2) 1) =
        value 1 (Z.b2z (source st i rd_addr =? r))).
      rewrite (Z.mod_small _ _ A), (Z.mod_small r (2^5) ltac:(lia)). destruct (_ =? _);reflexivity. }
    assert (En : ev d st (node (key (src i wen))) = value 1 (Z.b2z (source st i wen =? 1))).
    { rewrite Yv. destruct (bool1 _ Y) as [b ->]. destruct b;reflexivity. }
    pose proof (logical _ _ H _ _ _ _ _ X En Eq) as Hit.
    pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ M ltac:(lia) Hit Data
      (IH l ltac:(lia) I W)) as Q.
    unfold replay,event. cbn [newest latest].
    destruct ((_ =? _) && (_ =? _));exact Q.
Qed.
End Cycle.

Definition base prev p := word prev (id (current p)).
Theorem captured start env snapshots j p :
  DutTrace.legal start env snapshots (S j) -> StateNextPlan.valid p ->
  0 < regno p < 32 ->
  let prev := fst (snapshots j) in let st := fst (snapshots (S j)) in
  word st (id (after p)) =
  replay st (regno p) (if word (env j) reset_n_id =? 1 then base prev p else 0) 8.
Proof.
  intros L [A [B [M [S0 W]]]] R prev st.
  destruct (DutEdge.at_edge _ _ _ _ L) as [a [J U]].
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [I D]]].
  destruct (Frame.at_edge _ _ _ _ L) as [f F].
  destruct (D _ _ _ Retire.reset_row) as [z [Z V]]. destruct (bool1 z Z) as [b ->].
  assert (Reset : rd d prev 2 = value 1 (Z.b2z b)) by exact (eq_trans (I _ _ _ Retire.reset_row) V).
  destruct (StateNextBase.tap32 _ _ H _ _ _ A) as [X T].
  pose proof (masked_value d prev H _ 32 _ _ _ M ltac:(lia) X Reset T) as Guard.
  pose proof (transfer _ _ _ _ _ H F J U _ _ _ _ S0 (width_of _ _ _ M) ltac:(lia) Guard) as Save.
  pose proof (WbBase.observed_pin _ _ _ _ _ Save) as Y.
  destruct (step f st F _ _ _ _ R (Nat.le_refl 8) B W) as [_ E].
  pose proof (WbBase.observed_pin _ _ _ _ _ E) as Q.
  unfold word at 1 2. unfold after. fold st prev in Y,Q.
  change (sfind reset_n_id (env j) = value 1 (Z.b2z b)) in V.
  rewrite Q,V. unfold word at 1. rewrite Y. destruct b;reflexivity.
Qed.
End StateNextStep.
