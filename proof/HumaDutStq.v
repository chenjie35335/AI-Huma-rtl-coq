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
Module Stq.
(* Per-lane certificate of the combinational path between the selected
   lp_stq_t entry and the observation flops. *)
Record pin := Pin { id : Z; pg : nat; ix : nat }.
Definition at_pin k w := located (pg k) (ix k) (id k) w.
Definition drives k w e := row_at cells (pg k) (ix k) = Some (assignment (id k) w e).
Definition ref k := node (id k).
Definition field k o := Tap (id k) 166 (Some o) (pg k) (ix k).
Definition sl k o w := tap_expr w (field k o).
Definition either a b f :=
  let bits := join 2 1 (ref a) (ref b) in
  VExprCond (VExprBinOp VBinBAnd bits (VExprBinOp VBinSub bits (RV.lit 2 1))) (ref f)
    (VExprCond (VExprPriSelectConstRange bits (RV.num 1) (RV.num 1)) (RV.lit 4 1)
      (VExprCond (VExprPriSelectConstRange bits (RV.num 0) (RV.num 0)) (RV.lit 4 2) (RV.lit 4 4))).
Record path := Path { entry : pin; accept : pin; live : pin; unsup : pin; issue : pin;
  normal : pin; sc : pin; en : pin; byte : pin; half : pin; fill : pin; bytes : pin }.
Definition valid t :=
  at_pin (entry t) 166 /\ at_pin (accept t) 1 /\
  drives (live t) 1 (VExprBinOp VBinLAnd (ref (accept t)) (node 175015)) /\
  drives (unsup t) 1 (VExprUniOp VUniNot (sl (entry t) 158 1)) /\
  drives (issue t) 1 (VExprBinOp VBinLAnd (ref (live t)) (ref (unsup t))) /\
  drives (normal t) 1 (VExprUniOp VUniNot (sl (entry t) 160 1)) /\
  drives (sc t) 1 (VExprBinOp VBinLOr (ref (normal t)) (sl (entry t) 159 1)) /\
  drives (en t) 1 (VExprBinOp VBinLAnd (ref (issue t)) (ref (sc t))) /\
  drives (byte t) 1 (VExprUniOp VUniNot (sl (entry t) 52 2)) /\
  drives (half t) 1 (VExprBinOp VBinEq (sl (entry t) 52 2) (RV.lit 2 1)) /\
  input_at (id (fill t)) (pg (fill t)) (ix (fill t)) /\
  drives (bytes t) 4 (either (byte t) (half t) (fill t)).
Definition flagbit st t o := pick st 1 (field (entry t) o) =? 1.
Definition sizecode st t := pick st 2 (field (entry t) 52).
Definition cm st t := LoadLogic.flag st (id (accept t)).
Definition flush st := LoadLogic.flag st 89879.
Definition enable st t := cm st t && negb (flush st) && negb (flagbit st t 158) &&
                          (negb (flagbit st t 160) || flagbit st t 159).
Definition data st t := pick st 32 (field (entry t) 55).
Definition addr st t := pick st 32 (field (entry t) 87).
Lemma flush_rows : located 287 110 89879 1 /\
  row_at cells 288 208 = Some (eqn 175015 (VExprUniOp VUniNot (node 89879))).
Proof. vm_compute. repeat constructor. Qed.
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Hypothesis U : routed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma field_bit t o : at_pin (entry t) 166 -> 0 <= o < 166 ->
  ev d st (sl (entry t) o 1) = value 1 (Z.b2z (flagbit st t o)).
Proof.
  intros T O. assert (P:proper 1 (field (entry t) o)) by (split;[exact T|change (0 <= o /\ o+1 <= 166 /\ 166 < 2^32);lia]).
  destruct (good_tap _ _ H 1 (field (entry t) o) ltac:(lia) P) as [N E].
  unfold sl,flagbit. rewrite E. change (0 <= pick st 1 (field (entry t) o) < 2) in N.
  destruct (pick st 1 (field (entry t) o) =? 1) eqn:A.
  - apply Z.eqb_eq in A. now rewrite A.
  - apply Z.eqb_neq in A. rewrite (ltac:(lia) : pick st 1 (field (entry t) o) = 0). reflexivity.
Qed.
Lemma conjunction k a b x y :
  drives k 1 (VExprBinOp VBinLAnd (node a) (node b)) ->
  B a x -> B b y -> B (id k) (x && y).
Proof.
  intros T X Y. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,node,RV.resize,RV.cast. cbn [evalExpr sfbits].
  unfold PhysicalGuard.read in X,Y. rewrite X,Y. destruct x,y;reflexivity.
Qed.
Lemma neg k e x : drives k 1 (VExprUniOp VUniNot e) ->
  ev d st e = value 1 (Z.b2z x) -> B (id k) (negb x).
Proof.
  intros T X. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,RV.resize,RV.cast in *. cbn [evalExpr sfbits].
  rewrite X. destruct x;reflexivity.
Qed.
Lemma result k w e x : drives k w e -> rd d st (id k) = value w x -> word st (id k) = x.
Proof.
  intros T X. pose proof (read_eq d st (id k) (proj1 (lookup _ _ H _ _ _ T))) as D.
  unfold word. rewrite <- D,X. reflexivity.
Qed.
Lemma enabled t : valid t -> word st (id (en t)) = Z.b2z (enable st t).
Proof.
  intros [T [A [L [S [I [N [C [V _]]]]]]]].
  pose proof (LoadLogic.tap_bit _ _ H _ _ _ (proj1 flush_rows)) as X.
  pose proof (neg (Pin 175015 288 208) _ _ (proj2 flush_rows) X) as F.
  pose proof (conjunction _ _ _ _ _ L (LoadLogic.tap_bit _ _ H _ _ _ A) F) as Y.
  pose proof (neg _ _ _ S (field_bit t 158 T ltac:(lia))) as Z.
  pose proof (conjunction _ _ _ _ _ I Y Z) as W.
  pose proof (neg _ _ _ N (field_bit t 160 T ltac:(lia))) as R.
  assert (D : B (id (sc t)) (negb (flagbit st t 160) || flagbit st t 159)).
  { pose proof (field_bit t 159 T ltac:(lia)) as P.
    apply (compute _ _ H _ _ _ _ _ _ C).
    unfold ev,RV.resize,RV.cast,ref,node in *. cbn [evalExpr sfbits].
    unfold PhysicalGuard.read in R. rewrite R,P.
    destruct (flagbit st t 160),(flagbit st t 159);reflexivity. }
  exact (result _ _ _ _ V (conjunction _ _ _ _ _ V W D)).
Qed.
Lemma width_path t : valid t ->
  sample st 6 (Tap (id (bytes t)) 4 (Some 0) (pg (bytes t)) (ix (bytes t))) =
    HumaStore.width (sizecode st t).
Proof.
  intros [T [_ [_ [_ [_ [_ [_ [_ [A [B0 [I C]]]]]]]]]]].
  assert (P : proper 2 (field (entry t) 52)) by (split;[exact T|vm_compute;repeat constructor;discriminate]).
  destruct (good_tap _ _ H 2 _ ltac:(lia) P) as [N E].
  fold (sizecode st t) in N,E. fold (sl (entry t) 52 2) in E.
  change (0 <= sizecode st t < 4) in N.
  assert (Cases : sizecode st t = 0 \/ sizecode st t = 1 \/ sizecode st t = 2 \/ sizecode st t = 3) by lia.
  assert (X : B (id (byte t)) (sizecode st t =? 0)).
  { apply (compute _ _ H _ _ _ _ _ _ A). unfold ev,RV.resize,RV.cast in *.
    cbn [evalExpr sfbits]. rewrite E. destruct Cases as [-> | [-> | [-> | ->]]];reflexivity. }
  assert (Y : B (id (half t)) (sizecode st t =? 1)).
  { apply (compute _ _ H _ _ _ _ _ _ B0). unfold ev,RV.resize,RV.cast in *.
    cbn [evalExpr sfbits]. rewrite E. destruct Cases as [-> | [-> | [-> | ->]]];reflexivity. }
  destruct (U _ _ _ I) as [u R].
  assert (Z : rd d st (id (bytes t)) = value 4
    (if sizecode st t =? 0 then 1 else if sizecode st t =? 1 then 2 else 4)).
  { apply (compute _ _ H _ _ _ _ _ _ C).
    unfold PhysicalGuard.read in X,Y. unfold rd in R.
    unfold ev,RV.resize,RV.cast,either,ref,join,node,RV.cast. cbn [evalExpr sfbits].
    rewrite X,Y,R. destruct Cases as [-> | [-> | [-> | ->]]];reflexivity. }
  change (bitSlice (word st (id (bytes t))) 0 3 * 8 = HumaStore.width (sizecode st t)).
  rewrite (result _ _ _ _ C Z). destruct Cases as [-> | [-> | [-> | ->]]];reflexivity.
Qed.
End Run.
Lemma on_trace start env snapshots k :
  DutTrace.legal start env snapshots k ->
  exists d, observed d (fst (snapshots k)) /\ routed d (fst (snapshots k)).
Proof.
  intros L. destruct (DutInput.at_edge _ _ _ _ L) as [d [F [A B]]].
  exists d. split;[exact F|]. intros f p n U. unfold input_at in U.
  destruct (row_at inputs p n) as [[j w b a e]|] eqn:E; [|contradiction].
  destruct a; [contradiction|]. change (j=f) in U. subst f.
  destruct (B _ _ _ E) as [v [_ V]]. eexists. exact (eq_trans (A _ _ _ E) V).
Qed.
End Stq.
