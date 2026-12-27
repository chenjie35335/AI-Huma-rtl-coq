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
From Huma Require Import HumaDutArbIssue HumaDutArbExec HumaDutArbResults HumaDutArbReplay
  HumaDutExLoadMux HumaDutExLoadPaths HumaDutExLoadResponse HumaDutExLoadPackets
  HumaDutExLoadQueue HumaDutExLoadFinal.
Import ExLoadMux ExLoadResponse ExLoadPackets ExLoadFinal.
Module ExLoadReplay.
Definition origin := (packet * packet * ExLoadQueue.lane)%type.
Definition hit st a c (s:origin) :=
  let dst := chosen st c (fst s) (target_tag st) in
  let mask := chosen st c (fst s) (fun p => pick st 32 (depends p)) in
  (flag st PhysicalGuard.running &&
    (negb (flag st 89879) && active st c && negb (dst =? 0) &&
     negb (flag st 236994 && negb (Z.land mask (word st 165934) =? 0)))) &&
  (dst =? a).
Fixpoint outputs st a cs ss :=
  match cs,ss with
  | c::ct,s::stail => let tail := outputs st a ct stail in
    if hit st a c s then response st c s :: tail else tail
  | _,_ => [] end.
Definition loads st a := outputs st a ExLoadPaths.channels sources.
Definition others st a :=
  ArbResults.outputs_of st a (skipn 4 ArbIssue.lanes) (skipn 4 ArbExec.routes).
Definition results st a := (loads st a ++ others st a)%list.
Lemma enabled st a l c s :
  ExLoadPaths.linked l c -> checked st c s ->
  ArbIssue.match_tag st a l = hit st a c s.
Proof.
  intros (V & E & P & T & _) [(X & Y & Z0 & D & _) _].
  unfold ArbIssue.match_tag,ArbKill.keep,ArbVectors.tag,ArbVectors.fetch,hit.
  rewrite V,E,P,T. cbn [ArbBus.read pick key offset direct].
  rewrite X,Z0,Y,D.
  destruct (flag st PhysicalGuard.running);[|reflexivity].
  destruct (chosen st c (fst s) (target_tag st) =? 0);reflexivity.
Qed.
Lemma selected st a l c s :
  ExLoadPaths.linked l c -> checked st c s ->
  ArbIssue.match_tag st a l = true -> ArbIssue.data st l = response st c s.
Proof.
  intros (_ & E & _ & _ & D) C M.
  unfold ArbIssue.match_tag,ArbKill.keep in M. rewrite E in M.
  apply andb_true_iff in M as [M _]. apply andb_true_iff in M as [R M].
  apply andb_true_iff in M as [M _]. apply andb_true_iff in M as [_ G].
  apply Z.eqb_eq in G. unfold ArbIssue.data,ArbVectors.data,ArbVectors.fetch.
  rewrite D,R. exact (proj2 (activated _ _ _ C G)).
Qed.
Lemma first st a ls cs ss :
  Forall2 ExLoadPaths.linked ls cs -> Forall2 (checked st) cs ss ->
  ArbIssue.replies st a ls = outputs st a cs ss.
Proof.
  intro L. revert ss. induction L as [|l c ls cs V L IH];intros ss F;[reflexivity|].
  inversion F as [|c' s cs' ss' C Q];subst.
  specialize (IH _ Q). unfold ArbIssue.replies in *. cbn [filter outputs].
  rewrite <- (enabled st a _ _ _ V C).
  destruct (ArbIssue.match_tag st a l) eqn:G;[|exact IH].
  cbn [map]. now rewrite IH,(selected _ _ _ _ _ V C G).
Qed.
Lemma rest n ls rs : Forall2 ArbExec.linked ls rs ->
  Forall2 ArbExec.linked (skipn n ls) (skipn n rs).
Proof.
  intro T. revert n. induction T;intros [|n];cbn [skipn];try constructor;auto.
Qed.
Local Opaque ArbIssue.lanes ArbExec.routes ExLoadPaths.channels sources.
Theorem replace_results start env snapshots j a : DutTrace.legal start env snapshots j ->
  let st := fst (snapshots j) in ArbResults.results st a = results st a.
Proof.
  intros L st. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  unfold ArbResults.results,results,loads,others.
  rewrite <- (ArbResults.bus d st a _ _ H ArbExec.routes_checked).
  transitivity (ArbIssue.replies st a (firstn 4 ArbIssue.lanes) ++
                ArbIssue.replies st a (skipn 4 ArbIssue.lanes))%list.
  - unfold ArbIssue.replies. rewrite <- map_app, <- filter_app,firstn_skipn. reflexivity.
  - f_equal.
    + exact (first st a _ _ _ ExLoadPaths.attached (ExLoadFinal.on_trace _ _ _ _ L)).
    + exact (ArbResults.bus d st a _ _ H (rest 4 _ _ ArbExec.routes_checked)).
Qed.
Local Opaque results ArbResults.results.
Definition advance st after a prior :=
  if flag after PhysicalGuard.running then
    match results st a with
    | [] => prior
    | v::tl => Z.lor v (fold_right Z.lor 0 tl) end
  else 0.
Fixpoint replay (snapshots:nat->IFF) a j :=
  match j with
  | O => 0
  | S k => advance (fst (snapshots k)) (fst (snapshots j)) a (replay snapshots a k)
  end.
Definition read snapshots j i :=
  let a := Prf.preg (fst (snapshots j)) i in
  if a =? 0 then 0 else replay snapshots a j.
Theorem replace_advance start env snapshots j a after x :
  DutTrace.legal start env snapshots j ->
  let st := fst (snapshots j) in ArbReplay.advance st after a x = advance st after a x.
Proof. intro L. unfold ArbReplay.advance,advance. now rewrite (replace_results _ _ _ _ a L). Qed.
Theorem replace_replay start env snapshots j a :
  DutTrace.legal start env snapshots j -> ArbReplay.replay snapshots a j = replay snapshots a j.
Proof.
  induction j as [|j IH];intro L;[reflexivity|].
  pose proof (DutEdge.previous _ _ _ _ L) as P.
  cbn [ArbReplay.replay replay]. rewrite (IH P). exact (replace_advance _ _ _ _ _ _ _ P).
Qed.
Theorem on_trace start env snapshots j i :
  DutTrace.legal start env snapshots j -> ArbReplay.read snapshots j i = read snapshots j i.
Proof. intro L. unfold ArbReplay.read,read. now rewrite (replace_replay _ _ _ _ _ L). Qed.
End ExLoadReplay.
