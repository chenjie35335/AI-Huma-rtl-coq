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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutLoadCore HumaDutMatchTree HumaDutMatchDispatch.
Import LoadLogic MatchTree MatchDispatch.
Module MatchMux.
Record branch := Branch { res:link; cond:link; src_lane:lane }.
Definition mux_expr (bs:list branch) :=
  match bs with [] => RV.lit 146 0 | b::_ => op (res b) end.
Definition stage b tail :=
  drives (res b) 146 (VExprCond (op (cond b)) (expr (layout (src_lane b))) (mux_expr tail)).
Fixpoint verified bs :=
  match bs with
  | [] => True
  | b::tail => stage b tail /\ atwidth (cond b) 1 /\ verified tail
  end.
Fixpoint chosen st bs :=
  match bs with
  | [] => None
  | b::tail => if flag st (id (cond b)) then Some (src_lane b) else chosen st tail
  end.
Definition eval st bs :=
  match chosen st bs with Some r => contents st (layout r) | None => 0 end.
Section Check.
Variables d st:State.
Hypothesis H:observed d st.
Lemma decode bs : verified bs -> Forall (fun b => well (layout (src_lane b))) bs ->
  good d st 146 (mux_expr bs) (eval st bs).
Proof.
  induction bs as [|b tail IH].
  - intros. unfold eval. cbn [chosen]. split;[lia|reflexivity].
  - intros (D & T & R) F. inversion F as [|? ? W Y]; subst.
    pose proof (evaluate d st _ H W) as X.
    rewrite width in X.
    pose proof (tap_bit d st H _ _ _ T) as G.
    pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ D ltac:(lia) G X (IH R Y)) as M.
    unfold eval in *. cbn [chosen]. destruct (flag st (id (cond b)));exact M.
Qed.
Lemma selected bs r : chosen st bs = Some r -> In r (map src_lane bs).
Proof.
  induction bs as [|b tail IH];[discriminate|].
  cbn [chosen map]. destruct (flag st (id (cond b)));[intro E;injection E as ->;left;reflexivity|].
  intro E. right. exact (IH E).
Qed.
Theorem read b tail : verified (b::tail) ->
  map src_lane (b::tail) = rev dispatch ->
  view (word st (id (res b))) =
    match chosen st (b::tail) with Some r => bundle st r | None => (0,0,0) end.
Proof.
  intros V P.
  assert (L : Forall (fun r => well (layout r)) (map src_lane (b::tail))).
  { rewrite P. apply Forall_rev. exact checked. }
  pose proof (proj2 (decode _ V (proj1 (Forall_map _ _ _) L))) as A.
  change (rd d st (id (res b)) = value 146 (eval st (b::tail))) in A.
  rewrite (proj1 (typed _ _ H _ _ _ _ (width_of _ _ _ (proj1 V)))) in A.
  unfold word. rewrite A.
  change (view (eval st (b::tail)) = match chosen st (b::tail) with Some r => bundle st r | None => (0,0,0) end).
  unfold eval. destruct (chosen st (b::tail)) as [r|] eqn:E; [|reflexivity].
  exact (layout_reads d st _ H (proj1 (Forall_forall _ _) L r (selected _ _ E))).
Qed.
End Check.
End MatchMux.
