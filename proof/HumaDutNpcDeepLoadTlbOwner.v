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

From Huma Require Import HumaDutNpcDeepLoadTlbLane HumaDutStqStaMode.
Import NpcDeepLoadTlbLane.

From Huma Require Import HumaDutNpcDeepLoadTlbRecord HumaDutNpcDeepLoadTlbChannel HumaDutPtwNextDrob
 HumaDutPtwNextDport HumaDutPipelineSv32Load HumaDutStqStaMode.

From Huma Require Import HumaDutNpcDeepStaTlbPins HumaDutNpcDeepStaTlbRoute HumaDutNpcDeepLoadTlbLast
 HumaDutNpcDeepLdIqLsuSticky HumaDutMatchPath.
From Huma Require Import HumaDutNpcDeepStaTlbOwner HumaDutNpcDeepStaTlbLdGate HumaDutNpcDeepStaTlbLdArray HumaDutNpcDeepLdIqLsuStage HumaDutRobFlags HumaDutReadRoute.
Module NpcDeepLoadTlbOwner.
Import NpcDeepStaTlbPins NpcDeepStaTlbRoute.
Import NpcDeepStaTlbOwner NpcDeepStaTlbLdGate.
Definition lane_at n := NpcDeepStaTlbLdArray.lane (path_at n).
Lemma active d st n:observed d st -> (n<4)%nat ->
 NpcDeepLoadTlbLane.valid st (path_at n) -> flag st (id(valid(lane_at n)))=true.
Proof.
 intros H N V. set (i:=path_at n).
 assert (I:(14<=i<18)%nat) by (unfold i,path_at;lia).
 destruct (NpcDeepStaTlbLdGate.check _ I) as [A B].
 destruct (NpcDeepLdIqLsuStage.verified i I) as (_&_&_&_&P&Q&_&X&Y&_&N0&F&_).
 pose proof (logical _ _ H _ _ _ _ _ N0 (RobFlags.bit_at _ _ H _ P) (RobFlags.bit_at _ _ H _ Q)) as M.
 pose proof (logical _ _ H _ _ _ _ _ A M (tap_bit _ _ H _ _ _ X)) as G.
 pose proof (logical _ _ H _ _ _ _ _ F M (tap_bit _ _ H _ _ _ Y)) as D.
 pose proof (ReadRoute.bit_value _ _ _ _ (NpcDeepLdIqLsuSticky.logical_or _ _ _ _ _ _ _ H B G D)) as T.
 assert (U:flag st (id(success i))=true).
 { unfold i. do 4 (destruct n as [|n];[exact V|]);lia. }
 unfold lane_at. fold i. rewrite T. rewrite (ReadRoute.bit_value _ _ _ _ G) in U.
 rewrite U;reflexivity.
Qed.
Definition unique (s:nat->IFF) j i k n:=
 let q:=PtwDrob.robno (fst(s j)) i in
 pick (fst(s k)) 7 (rob (lane_at n))=q /\
 avoids (fst(s k)) q (firstn (6-n) lanes) /\
 forall t,(k<t<j)%nat -> avoids (fst(s t)) q lanes.
Lemma dispatch st q n:(n<4)%nat -> fire st q (lane_at n)=true ->
 avoids st q (firstn (6-n) lanes) -> route st q lanes=Some (id(PtwDport.result(NpcDeepLoadTlbChannel.channel n))).
Proof.
 intros N F G. rewrite <- (firstn_skipn (6-n) lanes),skip by exact G.
 assert (D:skipn (6-n) lanes=lane_at n::skipn (S (6-n)) lanes /\
  destination (lane_at n)=id(PtwDport.result(NpcDeepLoadTlbChannel.channel n))).
 { do 4 (destruct n as [|n];[split;reflexivity|]);lia. }
 rewrite (proj1 D). cbn [route]. rewrite F,(proj2 D). reflexivity.
Qed.
Theorem assigned init env s j i k n:DutTrace.legal init env s j -> (i<8)%nat -> (k<j)%nat ->
 (n<4)%nat -> NpcDeepLoadTlbLane.valid (fst(s k)) (path_at n) ->
 PipelineSv32Load.permit (fst(s j)) i=true -> StqStaMode.direct (fst(s j))=false ->
 unique s j i k n -> NpcDeepLoadTlbRecord.origin s j i k n.
Proof.
 intros L I K N V P M [A [B C]]. apply (NpcDeepLoadTlbLast.latest _ _ _ _ _ _ _ L I K P M).
 pose proof (proj1 (PtwDrob.on_trace _ _ _ _ _ L I)) as Q.
 pose proof (MatchPath.earlier _ _ _ _ k L ltac:(lia)) as T. split.
 - rewrite (selected_at _ _ _ _ _ T Q). refine (dispatch _ _ _ N _ B).
   destruct (Frame.at_edge _ _ _ _ T) as [d H].
   unfold fire. rewrite (active _ _ _ H N V),A,Z.eqb_refl. reflexivity.
 - intros t R. rewrite (selected_at _ _ _ _ _ (MatchPath.earlier _ _ _ _ t L ltac:(lia)) Q).
   rewrite <- (app_nil_r lanes), (skip _ _ _ [] (C t R)). reflexivity.
Qed.
End NpcDeepLoadTlbOwner.

