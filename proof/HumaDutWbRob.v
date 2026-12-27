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
Module WbRob.
(* Integer ports have descending hardware numbers 5 .. 0, following
   the four LSU producers in the registered PRF input bus. *)
Record winner := Winner {
  packet : link; live : link; unblocked : link; completion : link }.
Definition winners := [
  Winner (L 53237 378 16) (L 52919 296 102) (L 57524 0 298) (L 57525 296 955);
  Winner (L 53232 378 5) (L 52898 296 101) (L 57513 0 296) (L 57515 296 951);
  Winner (L 53226 379 187) (L 53223 322 703) (L 57503 0 294) (L 57504 325 148);
  Winner (L 53218 379 186) (L 53215 343 5) (L 57492 0 292) (L 57493 346 54);
  Winner (L 53210 379 185) (L 53207 322 699) (L 57481 0 290) (L 57482 325 125);
  Winner (L 53201 380 774) (L 53196 343 2) (L 57470 0 288) (L 57471 346 42)].
Definition slot w o := t (packet w) 193 o.
Definition rob_idx st w := pick st 7 (slot w 101).
Definition regtag st w := pick st 7 (slot w 146).
Definition enabled st w := flag st (id (completion w)).
Definition lane := (ArbIssue.lane * ArbExec.route)%type.
Definition mapping : list (winner * lane) :=
  List.combine winners (skipn 4 (List.combine ArbIssue.lanes ArbExec.routes)).
Definition wired w (l:ArbIssue.lane) r :=
  let q := snd l in
  proper 7 (slot w 101) /\ proper 7 (slot w 146) /\
  atwidth (live w) 1 /\
  drives (unblocked w) 1 (VExprUniOp VUniNeg (RV.resize 1 (RV.lit 1 0))) /\
  drives (completion w) 1 (VExprBinOp VBinBAnd (op (live w)) (op (unblocked w))) /\
  drives (ArbKill.valid_in q) 1 (la (op (live w)) (tap_expr 1 (slot w 145))) /\
  ArbKill.dest_en q = slot w 145 /\ ArbKill.deps q = slot w 113 /\
  ArbExec.regtag r = slot w 146 /\ ArbExec.no r = slot w 160 /\
  ArbExec.linked l r /\ ArbSources.linked (fst l) q /\
  ArbLatch.valid (fst l) /\ ArbVectors.fields (fst l).
Lemma checked : Forall (fun e => wired (fst e) (fst (snd e)) (snd (snd e))) mapping.
Proof. do 6 (apply Forall_cons; [vm_compute;repeat constructor;discriminate|]). constructor. Qed.
Lemma wiring w l r : In (w,(l,r)) mapping -> wired w l r.
Proof. intro I. exact (proj1 (Forall_forall _ _) checked _ I). Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma grant w l r :
  wired w l r ->
  flag st (id (ArbKill.valid_in (snd l))) = true ->
  enabled st w = true.
Proof.
  intros (_ & _ & V & U & C & D & E & _ & _ & _ & _ & [K _] & _) Q.
  pose proof (tap_bit d st H _ _ _ V) as X.
  assert (G : PhysicalGuard.read d st (id (unblocked w)) true).
  { apply (compute d st H _ _ _ _ _ _ U). reflexivity. }
  unfold enabled. rewrite (ReadRoute.bit_value _ _ _ _
    (gate_and _ _ H _ _ _ _ _ _ _ C X G)).
  destruct K as [_ [T _]]. rewrite E in T.
  destruct (good_tap d st H 1 _ ltac:(lia) T) as [Z B].
  destruct (bool1 _ Z) as [b Bv]. rewrite Bv in B.
  pose proof (logical d st H _ _ _ _ b D X B) as R.
  rewrite (ReadRoute.bit_value _ _ _ _ R) in Q.
  apply andb_true_iff in Q as [A _]. now rewrite A.
Qed.
Lemma issued w l r a :
  wired w l r -> ArbVectors.hit st a (fst l) = true ->
  enabled st w = true /\ regtag st w = a /\
  ArbVectors.data st (fst l) = ArbInteger.result st r /\
  0 <= rob_idx st w < 128.
Proof.
  intros W E. pose proof (grant _ _ _ W) as G.
  destruct W as (T & _ & _ & _ & _ & _ & _ & _ & R & _ & K & L & _).
  unfold ArbVectors.hit in E. rewrite (ArbSources.request d st _ _ H L) in E.
  apply andb_true_iff in E as [P Y]. apply andb_true_iff in P as [A B].
  unfold ArbKill.keep in B. apply andb_true_iff in B as [B _].
  apply andb_true_iff in B as [B _]. apply andb_true_iff in B as [_ B].
  pose proof (ArbExec.path d st _ _ H K) as D.
  destruct K as [M [N _]].
  split;[exact (G B)|]. split.
  - unfold ArbVectors.tag,ArbVectors.fetch in Y. rewrite M,A,R in Y.
    exact (proj1 (Z.eqb_eq _ _) Y).
  - split.
    + unfold ArbVectors.data,ArbVectors.fetch. rewrite N,A.
      rewrite <- (ArbInteger.selected _ _ H). exact D.
    + exact (proj1 (good_tap _ _ H 7 _ ltac:(lia) T)).
Qed.
End Circuit.
End WbRob.
