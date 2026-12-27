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
Module ArbIssue.
Definition lane := (channel * ArbKill.request)%type.
Definition lanes := List.combine used requests.
Definition match_tag st a (l:lane) :=
  (flag st PhysicalGuard.running && ArbKill.keep st (snd l)) &&
  (ArbVectors.tag st (fst l) =? a).
Definition data st (l:lane) := ArbVectors.data st (fst l).
Definition replies st a ls := map (data st) (filter (match_tag st a) ls).
Definition union xs := match xs with
  | [] => None
  | _ => Some (fold_right Z.lor 0 xs) end.
Definition issue st a := union (replies st a lanes).
Definition raw st a cs :=
  if existsb (ArbVectors.hit st a) cs
  then Some (fold_right Z.lor 0 (map (ArbVectors.term st a) cs)) else None.
Lemma skip st a cs ds : a<>0 -> Forall idle cs ->
  raw st a (cs++ds) = raw st a ds.
Proof.
  intros A V. induction V as [|c cs T V IH];[reflexivity|].
  assert (E:ArbVectors.hit st a c=false).
  { unfold ArbVectors.hit,ArbVectors.tag,ArbVectors.fetch. unfold idle in T. rewrite T.
    destruct (flag st PhysicalGuard.running);cbn [ArbBus.read];
    rewrite (proj2 (Z.eqb_neq 0 a) ltac:(lia)),andb_false_r;reflexivity. }
  rewrite <- IH. unfold raw. cbn [app map fold_right existsb]. unfold ArbVectors.term.
  rewrite E,Z.lor_0_l. reflexivity.
Qed.
Lemma active d st a cs rs : observed d st -> Forall2 linked cs rs ->
  let xs := replies st a (List.combine cs rs) in
  existsb (ArbVectors.hit st a) cs = match xs with [] => false | _ => true end /\
  fold_right Z.lor 0 (map (ArbVectors.term st a) cs) = fold_right Z.lor 0 xs.
Proof.
  intros H T. induction T as [|c r cs rs W T IH];[split;reflexivity|].
  assert (E:ArbVectors.hit st a c = match_tag st a (c,r)).
  { unfold ArbVectors.hit,match_tag. rewrite (request d st _ _ H W). reflexivity. }
  destruct IH as [I V]. unfold replies in *. cbn [List.combine filter existsb map fold_right].
  rewrite <- E,I,V. unfold ArbVectors.term at 1. destruct (ArbVectors.hit st a c);
    [split;reflexivity|rewrite Z.lor_0_l;split;reflexivity].
Qed.
Lemma route d st a : observed d st -> a<>0 -> ArbVectors.issue st a = issue st a.
Proof.
  intros H A. change (raw st a ports = union (replies st a lanes)).
  rewrite <- (firstn_skipn 8 ports), (skip _ _ _ _ A tied).
  destruct (active d st a _ _ H links) as [I V]. unfold raw.
  change ((if existsb (ArbVectors.hit st a) used then Some
    (fold_right Z.lor 0 (map (ArbVectors.term st a) used)) else None) = union (replies st a lanes)).
  rewrite I,V. unfold lanes. destruct (replies _ _ _);reflexivity.
Qed.
Theorem on_trace start env snapshots j a :
  DutTrace.legal start env snapshots (S j) -> a<>0 ->
  let st := fst (snapshots j) in let after := fst (snapshots (S j)) in
  write after a = if flag after PhysicalGuard.running then issue st a else Some 0.
Proof.
  intros L A st after. pose proof (DutEdge.previous _ _ _ _ L) as P.
  destruct (Frame.at_edge _ _ _ _ P) as [d H].
  rewrite <- (route d st a H A). unfold st. rewrite <- (ArbVectors.pending _ _ _ _ a P).
  exact (ArbLatch.on_trace _ _ _ _ a L).
Qed.
End ArbIssue.
