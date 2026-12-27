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
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutWbRob HumaDutWbRobSelect HumaDutRobDoneIndex.
Module WbRobMask.
Import WbRob.
(* A 7-bit ROB field carries three pending bits above four fault bits.
   The latter can change on writeback and are deliberately unconstrained. *)
Record low4 := Low4 { a:link; b:link; c:link; e:link }.
Record seed := Seed { pending_q:link; flags:low4 }.
Record stage := Stage { cleared:link; updated:low4; out:link }.
Inductive source := Start (q:seed) | Next (l:link).
Definition nibble y := join 4 2 (join 2 1 (op (a y)) (op (b y))) (join 2 1 (op (c y)) (op (e y))).
Definition union x y := join 7 4 (op x) (nibble y).
Definition whole src :=
  match src with Start q => union (pending_q q) (flags q) | Next l => op l end.
Definition upper src :=
  match src with Start q => op (pending_q q) | Next l => tap_expr 3 (t l 7 4) end.
Definition pending st src :=
  match src with Start q => word st (id (pending_q q)) | Next l => bitSlice (word st (id l)) 4 7 end.
Definition index n := Z.of_nat n.
Definition first_flag n := RobIndex.phy_idx n.
Definition sel w n := WbRobSelect.selector w (index n).
Definition mask k := L (89615+14*Z.of_nat k) 0 (330+k).
Definition masked src k := VExprBinOp VBinBAnd (upper src) (op (mask k)).
Definition driver s src w n := VExprCond (node (sel w n)) (union (cleared s) (updated s)) (whole src).
Definition lookup_fn := nat -> nat -> option RV.equation.
Definition shape (f:lookup_fn) l w :=
  match f (ReadZero.page l) (idx l) with
  | Some (RV.Eqn j u _ None _) => j = id l /\ u = w
  | _ => False end.
Definition eqn_at (f:lookup_fn) l w v :=
  f (ReadZero.page l) (idx l) = Some (assignment (id l) w v).
Definition four f y := shape f (a y) 1 /\ shape f (b y) 1 /\ shape f (c y) 1 /\ shape f (e y) 1.
Definition base f n q :=
  id (pending_q q) = first_flag n /\ shape f (pending_q q) 3 /\ four f (flags q).
Definition path f n k w src s :=
  eqn_at f (cleared s) 3 (masked src k) /\ four f (updated s) /\
  eqn_at f (out s) 7 (driver s src w n).
Fixpoint chain f n k src ws ss :=
  match ws,ss with
  | [],[] => True
  | w::us,s::ts => path f n k w src s /\ chain f n (S k) (Next (out s)) us ts
  | _,_ => False end.
Record row := Row { init:seed; stages:list stage }.
Definition checked f n r := base f n (init r) /\ chain f n O (Start (init r)) (rev winners) (stages r).
Fixpoint table f n rs :=
  match rs with [] => True | r::ts => checked f n r /\ table f (S n) ts end.
(* Decode a shared page once within each batch. *)
Definition decode (p:nat) := match nth_error cells p with
  | Some page => match RV.decode page with Some rs => rs | None => [] end
  | None => [] end.
Definition cache ps : lookup_fn :=
  let decoded := map (fun p => (Z.of_nat p,decode p)) ps in
  fun p n => match find (fun q => Z.of_nat p =? fst q) decoded with
             | Some (_,xs) => nth_error xs n | None => row_at cells p n end.
Lemma cache_ok ps p n : cache ps p n = row_at cells p n.
Proof.
  unfold cache. destruct (find _ _) as [[i xs]|] eqn:E; [|reflexivity].
  apply find_some in E as [I T]. apply in_map_iff in I as [q [A _]].
  inversion A. subst i xs. cbn in T. apply Z.eqb_eq in T. assert (p=q) by lia. subst q.
  unfold decode,row_at. destruct (nth_error cells p) as [s|]; [destruct (RV.decode s)|];
    try reflexivity; destruct n;reflexivity.
Qed.
Lemma restore ps n rs : table (cache ps) n rs -> table (row_at cells) n rs.
Proof.
  revert n. induction rs as [|r rs IH]; [auto|]. intros n [T Q]. split;[|exact (IH _ Q)].
  destruct T as [A B]. split.
  - unfold base,four,shape in *. repeat rewrite cache_ok in A. exact A.
  - generalize dependent (rev winners). generalize dependent (stages r).
    generalize (Start (init r)) O. intros src k ss. revert src k.
    induction ss as [|s ts It]; intros src k [|w ws] T;try exact T.
    destruct T as [P R]. split; [|exact (It _ _ _ R)].
    unfold path,eqn_at,four,shape in *. repeat rewrite cache_ok in P. exact P.
Qed.
End WbRobMask.
