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

Import Bus.

From Huma Require Import HumaDutTrace HumaDutStq HumaDutStqWrite HumaDutStqStaTrRows
 HumaDutStqStaResult.
Import StqStaTrRows.

Import HumaNative.

From Huma Require Import HumaDutNpcDeepStaTlbLane.
Import NpcDeepStaTlbLane.

From Huma Require Import HumaDutPtwNextDrob.

From Huma Require Import HumaDutNpcDeepStaTlbOwner HumaDutNpcDeepStaTlbPins HumaDutNpcDeepStaTlbPeek
 HumaDutStqFastTypeQBTarget HumaDutStqFastTypeQBPayload HumaDutMatchPath HumaDutNpcDeepStaTlbStore
 HumaDutGprOriginLink HumaDutGprOrigin HumaDutGprOriginMatch HumaDutRobDonePort HumaDutRobDoneCursor
 HumaDutStqProtocol HumaDutLoadHistory.
Module NpcDeepStaTlbTag.
Import StqFastTypeQBPayload.
Lemma slot d st q n:observed d st -> 0<=q<64 -> (n<3)%nat ->
 StqStaResult.grant st q=Some(path_at n) -> word st (Stq.id (NpcDeepStaTlbPeek.slot n))=q.
Proof.
 intros H Q N G. unfold StqStaResult.grant in G.
 destruct (StqWrite.flag_of st (h2 (gates q))) eqn:C.
 - destruct n as [|[|[|n]]];try discriminate G;[|lia].
   exact (proj2 (StqFastTypeQBTarget.decode _ _ StqFastTypeQBTarget.p2 _ H Q (or_intror (or_intror eq_refl)) C)).
 - destruct (StqWrite.flag_of st (h1 (gates q))) eqn:B.
   + destruct n as [|[|[|n]]];try discriminate G.
     exact (proj2 (StqFastTypeQBTarget.decode _ _ StqFastTypeQBTarget.p1 _ H Q (or_intror (or_introl eq_refl)) B)).
   + destruct (StqWrite.flag_of st (h0 (gates q))) eqn:A;[|discriminate G].
     destruct n as [|[|[|n]]];try discriminate G.
     exact (proj2 (StqFastTypeQBTarget.decode _ _ StqFastTypeQBTarget.p0 _ H Q (or_introl eq_refl) A)).
Qed.
Theorem index init env s j i a b k n:DutTrace.legal init env s j -> (i<8)%nat ->
 StqProtocol.stores (LoadHistory.key (GprOriginMatch.insn (GprOrigin.source s j i)))=true ->
 span env s j i a b -> (a<k<j)%nat -> NpcDeepStaTlbStore.selected env s j i k n ->
 pick (fst(s k)) 7 (NpcDeepStaTlbPins.rob (NpcDeepStaTlbOwner.lane_at n))=PtwDrob.robno (fst(s j)) i.
Proof.
 intros L I K B R [N [G _]]. pose proof (MatchPath.earlier _ _ _ _ k L ltac:(lia)) as T.
 destruct (Frame.at_edge _ _ _ _ T) as [d H].
 destruct (StqFastTypeQBPayload.held _ _ _ _ _ _ _ L B) as (Q&W).
 rewrite (NpcDeepStaTlbPeek.tag _ _ _ _ _ T N), (slot _ _ _ _ H Q N G).
 etransitivity;[exact (eq_trans (eq_sym (StqFastTypeQBPayload.raw _ _ _ H Q)) (proj1 (W k ltac:(lia))))|].
 assert (Y:GprOrigin.source s j i<>0) by (intro X;rewrite X in K;discriminate).
 destruct j as [|j];[lia|]. symmetry.
 exact (eq_trans (GprOriginLink.row_id _ _ _ _ _ L I)
   (GprOriginLink.retained _ _ _ _ _ L (proj1 (RobPort.coordinates _ _ (RobCursor.on_trace _ _ _ _ L) I)) Y)).
Qed.
End NpcDeepStaTlbTag.
