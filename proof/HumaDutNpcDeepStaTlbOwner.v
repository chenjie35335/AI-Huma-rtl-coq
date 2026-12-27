From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutTrace HumaDutGuard HumaDutStqStaTrRows.
Import StqStaTrRows.

From Huma Require Import HumaDutNpcDeepStaTlbMode.
Import NpcDeepStaTlbMode.

Import HumaNative.

From Huma Require Import HumaDutNpcDeepStaTlbLane HumaDutStqStaMode.
Import NpcDeepStaTlbLane.

From Huma Require Import HumaDutNpcDeepStaTlbRecord HumaDutNpcDeepStaTlbChannel HumaDutPtwNextDrob
 HumaDutPtwNextDport HumaDutPipelineSv32Store HumaDutStqStaMode.

From Huma Require Import HumaDutNpcDeepStaTlbPins HumaDutNpcDeepStaTlbRoute HumaDutNpcDeepStaTlbLast
 HumaDutNpcDeepLdIqLsuSticky HumaDutMatchPath.
Module NpcDeepStaTlbOwner.
Import NpcDeepStaTlbPins NpcDeepStaTlbRoute.
Definition lane_at n := nth (2-n)%nat lanes (Lane (L 0 0 0) (Tap 0 0 None 0 0) 0).
Definition ok n:=nth n [L 96045 801 396;L 96061 805 155;L 96078 807 392] (L 0 0 0).
Definition fault n:=nth n [L 96048 801 397;L 96064 805 156;L 96081 807 393] (L 0 0 0).
Lemma connected n:(n<3)%nat -> drives (valid(lane_at n)) 1 (VExprBinOp VBinLOr (op (ok n)) (op (fault n))).
Proof. do 3 (destruct n as [|n];[intro;vm_compute;reflexivity|]);lia. Qed.
Lemma active d st n:observed d st -> (n<3)%nat ->
 NpcDeepStaTlbMode.valid st (path_at n) -> flag st (id(valid(lane_at n)))=true.
Proof.
 intros H N V. destruct StqStaTrRows.ok as [(A&B&_) [(C&D&_) (E&F&_)]].
 assert (T:atwidth (ok n) 1 /\ atwidth (fault n) 1 /\ flag st (id(ok n))=true).
 { destruct n as [|[|[|n]]];[exact (conj A (conj B V))|exact (conj C (conj D V))|exact (conj E (conj F V))|lia]. }
 destruct T as (X&Y&Z).
 pose proof (NpcDeepLdIqLsuSticky.logical_or _ _ _ _ _ _ _ H (connected _ N)
 (tap_bit _ _ H _ _ _ X) (tap_bit _ _ H _ _ _ Y)) as G. rewrite Z in G.
 unfold flag,word. rewrite (proj2 (PhysicalGuard.field _ _ _ _ G)). reflexivity.
Qed.
Definition avoids st q ls:=forall a,In a ls -> flag st (id(valid a))=true -> pick st 7 (rob a)<>q.
Definition unique (s:nat->IFF) j i k n:=
 let q:=PtwDrob.robno (fst(s j)) i in
 pick (fst(s k)) 7 (rob (lane_at n))=q /\
 avoids (fst(s k)) q (firstn (2-n) lanes) /\
 forall t,(k<t<j)%nat -> avoids (fst(s t)) q lanes.
Lemma skip st q ls rs:avoids st q ls -> route st q (ls++rs)=route st q rs.
Proof.
 induction ls as [|a ls IH];[reflexivity|]. intro G. cbn [app route].
 destruct (fire st q a) eqn:F.
 - unfold fire in F. rewrite andb_true_iff,Z.eqb_eq in F.
   exfalso. exact (G a (or_introl eq_refl) (proj1 F) (proj2 F)).
 - apply IH. intros b B. apply G. now right.
Qed.
Lemma dispatch st q n:(n<3)%nat -> fire st q (lane_at n)=true ->
 avoids st q (firstn (2-n) lanes) -> route st q lanes=Some (id(PtwDport.result(NpcDeepStaTlbChannel.channel n))).
Proof.
 intros N F G. rewrite <- (firstn_skipn (2-n) lanes),skip by exact G.
 assert (D:skipn (2-n) lanes=lane_at n::skipn (S (2-n)) lanes /\
  destination (lane_at n)=id(PtwDport.result(NpcDeepStaTlbChannel.channel n))).
 { do 3 (destruct n as [|n];[split;reflexivity|]);lia. }
 rewrite (proj1 D). cbn [route]. rewrite F,(proj2 D). reflexivity.
Qed.
Theorem assigned init env s j i k n:DutTrace.legal init env s j -> (i<8)%nat -> (k<j)%nat ->
 (n<3)%nat -> NpcDeepStaTlbMode.valid (fst(s k)) (path_at n) ->
 PipelineSv32Store.permit (fst(s j)) i=true -> StqStaMode.direct (fst(s j))=false ->
 unique s j i k n -> NpcDeepStaTlbRecord.origin s j i k n.
Proof.
 intros L I K N V P M [A [B C]]. apply (NpcDeepStaTlbLast.latest _ _ _ _ _ _ _ L I K P M).
 pose proof (proj1 (PtwDrob.on_trace _ _ _ _ _ L I)) as Q.
 pose proof (MatchPath.earlier _ _ _ _ k L ltac:(lia)) as T. split.
 - rewrite (selected_at _ _ _ _ _ T Q). refine (dispatch _ _ _ N _ B).
   destruct (Frame.at_edge _ _ _ _ T) as [d H].
   unfold fire. rewrite (active _ _ _ H N V),A,Z.eqb_refl. reflexivity.
 - intros t R. rewrite (selected_at _ _ _ _ _ (MatchPath.earlier _ _ _ _ t L ltac:(lia)) Q).
   rewrite <- (app_nil_r lanes), (skip _ _ _ [] (C t R)). reflexivity.
Qed.
End NpcDeepStaTlbOwner.
