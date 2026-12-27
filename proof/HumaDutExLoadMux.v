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
Import Select.
Module ExLoadMux.
Record line := Line { out : link; shadow : link; gated : link; fill : link;
                      primary : tap; secondary : tap }.
Record channel := Channel { valid : link; ld : link; sc : link;
  en : line; tag : line; data : line; deps : line; rob : line }.
Definition direct l w := Tap (id l) w None (ReadZero.page l) (idx l).
Definition trace c w x :=
  proper w (primary x) /\ proper w (secondary x) /\
  input_at (id (fill x)) (ReadZero.page (fill x)) (idx (fill x)) /\
  drives (gated x) w (VExprCond (op (sc c)) (tap_expr w (secondary x)) (RV.lit w 0)) /\
  drives (shadow x) w (VExprCond (op (ld c)) (op (fill x)) (op (gated x))) /\
  drives (out x) w (VExprCond (op (ld c)) (tap_expr w (primary x)) (op (shadow x))).
Definition certified c :=
  atwidth (ld c) 1 /\ atwidth (sc c) 1 /\
  drives (valid c) 1 (VExprBinOp VBinLOr (op (ld c)) (op (sc c))) /\
  trace c 1 (en c) /\ trace c 7 (tag c) /\ trace c 32 (data c) /\
  trace c 32 (deps c) /\ trace c 7 (rob c).
Definition active st c := flag st (id (ld c)) || flag st (id (sc c)).
Definition select st c w x :=
  if flag st (id (ld c)) then pick st w (primary x)
  else if flag st (id (sc c)) then pick st w (secondary x) else 0.
Definition result st c :=
  flag st (id (valid c)) = active st c /\
  word st (id (out (en c))) = select st c 1 (en c) /\
  word st (id (out (tag c))) = select st c 7 (tag c) /\
  word st (id (out (data c))) = select st c 32 (data c) /\
  word st (id (out (deps c))) = select st c 32 (deps c) /\
  word st (id (out (rob c))) = select st c 7 (rob c).
Section Circuit.
Variables d st : State.
Hypothesis H : observed d st.
Hypothesis R : routed d st.
Lemma write l w v :  atwidth l w -> rd d st (id l) = value w v -> word st (id l) = v.
Proof.
  intros L T. rewrite (proj1 (typed _ _ H _ _ _ _ L)) in T. unfold word; rewrite T; reflexivity.
Qed.
Lemma field c w x : 0<w -> atwidth (ld c) 1 -> atwidth (sc c) 1 ->
  trace c w x -> word st (id (out x)) = select st c w x.
Proof.
  intros W L S (P & Q & F & G & M & O).
  pose proof (tap_bit _ _ H _ _ _ L) as B.
  pose proof (tap_bit _ _ H _ _ _ S) as A.
  pose proof (good_tap _ _ H w _ W P) as X.
  pose proof (good_tap _ _ H w _ W Q) as Y.
  assert (Z0 : good d st w (RV.lit w 0) 0)
    by (split; [split;[lia|apply Z.pow_pos_nonneg;lia]|reflexivity]).
  destruct (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ G W A Y Z0) as [V T].
  pose proof (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ M)) as D.
  pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ O W B X D) as U.
  apply (write _ _ _ (width_of _ _ _ O)).
  unfold select. destruct (flag st (id (ld c))) eqn:E;[exact (proj2 U)|].
  assert (N : rd d st (id (shadow x)) = value w
      (if flag st (id (sc c)) then pick st w (secondary x) else 0)).
  { destruct (R _ _ _ F) as [v K].
    apply (compute _ _ H _ _ _ _ _ _ M). apply Pack.resize_same;[exact W|exact V|].
    unfold ev,op,node. cbn [evalExpr]. unfold rd in K.
    unfold PhysicalGuard.read in B. unfold ev,node in T. cbn [evalExpr] in T. now rewrite B,K,T. }
  rewrite <- (write _ _ _ (width_of _ _ _ M) N). exact (proj2 U).
Qed.
Lemma sampled c : certified c -> result st c.
Proof.
  intros (L & S & V & E & T & D & P & I).
  split.
  - apply (ReadRoute.bit_value d st). apply (compute _ _ H _ _ _ _ _ _ V).
    pose proof (tap_bit _ _ H _ _ _ L) as A.
    pose proof (tap_bit _ _ H _ _ _ S) as B.
    unfold active,ev,op,node,RV.resize,RV.cast. cbn [evalExpr].
    unfold PhysicalGuard.read in A,B. rewrite A,B.
    destruct (flag st (id (ld c))), (flag st (id (sc c)));reflexivity.
  - repeat split;apply field;try lia;assumption.
Qed.
End Circuit.
Lemma frame start env snapshots j : DutTrace.legal start env snapshots j ->
  let st := fst (snapshots j) in exists d, observed d st /\ routed d st.
Proof.
  intros L st. destruct (DutInput.at_edge _ _ _ _ L) as [d [F [A B]]].
  exists d. split; [exact F|].
  intros f p n U. unfold input_at in U.
  destruct (row_at inputs p n) as [[j' w b a e]|] eqn:E; [|contradiction].
  destruct a; [contradiction|]. change (j'=f) in U. subst f.
  destruct (B _ _ _ E) as [v [_ V]]. eexists. exact (eq_trans (A _ _ _ E) V).
Qed.
End ExLoadMux.
