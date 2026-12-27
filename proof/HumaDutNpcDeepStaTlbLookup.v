From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutTrace HumaDutEdge.

Import HumaNative.

From Huma Require Import HumaDutNpcDeepStaTlbPort HumaDutStqStaMode.
Import NpcDeepStaTlbPort.

From Huma Require Import HumaDutNpcDeepStaTlbRecord HumaDutPtwNextDrob HumaDutStqStaMode.

From Huma Require Import HumaDutNpcDeepStaTlbOwner HumaDutStqFastTypeQBPayload
 HumaDutStqFastTypeQBPayloadAge HumaDutNpcDeepStaTlbStore HumaDutGprOriginLink HumaDutGprOrigin
 HumaDutGprOriginMatch HumaDutRobDonePort HumaDutRobDoneCursor HumaDutStqProtocol HumaDutLoadHistory.

From Huma Require Import HumaDutNpcDeepStaTlbMap HumaDutNpcDeepStaTlbTag HumaDutPipelineStoreReport HumaDutSlots HumaDutStqStaStage.
From Huma Require Import HumaDutNpcDeepStaTlbMode.
Import NpcDeepStaTlbMode.

Import HumaNative.

From Huma Require Import HumaDutNpcDeepStaTlbSv32 HumaDutNpcDeepStaTlbPort HumaDutStqStaMode
 HumaDutWalkNext HumaDutPtwNextRefFault.
Import NpcDeepStaTlbSv32 NpcDeepStaTlbPort.

From Huma Require Import HumaDutNpcDeepStaTlbMap HumaDutNpcDeepStaTlbStore
 HumaDutNpcDeepStaTlbChannel HumaDutPtwNextDport HumaDutPtwNextDrobHistory
 HumaDutStqFastTypeQBPayload HumaDutStqFastTypeQBPayloadAge HumaDutStqStaStage
 HumaDutPtwNextRefFault HumaDutPipelineStoreReport HumaDutPipelineSv32Store HumaDutSlots
 HumaDutMatchPath HumaDutEdge.
From Huma Require Import HumaDutNpcDeepStaTlbRefill HumaDutNpcDeepStaTlbWitness HumaDutNpcDeepStaTlbForward HumaDutExLoadMux HumaDutReadZero HumaDutLoadCore.
Module NpcDeepStaTlbLookup.
Import NpcDeepStaTlbMap NpcDeepStaTlbStore StqFastTypeQBPayload StqFastTypeQBPayloadAge
 NpcDeepStaTlbWitness NpcDeepStaTlbRefill.
Lemma leaf_of old i st n:
 PipelineSv32Store.permit old i=true -> StqStaMode.direct old=false ->
 payload st n (WalkNext.data old i) -> leaf old i st n.
Proof.
 unfold PipelineSv32Store.permit. intros V D. rewrite D in V.
 unfold payload,leaf,root,child. cbv zeta.
 rewrite (NpcDeepStaTlbRecord.descends _ _ _ _ V).
 destruct (PtwRefFault.table _);cbn [negb];tauto.
Qed.
Definition access (s:nat->IFF) j i k n:=
 let old:=fst(s j) in let st:=fst(s k) in
 StqStaMode.direct st=StqStaMode.direct old /\
 (StqStaMode.direct old=false -> leaf old i st n \/
   (NpcDeepStaTlbRecord.origin s j i k n \/ isolated s j i k n)).
Definition inputs env s j i:=
 forall a b,span env s j i a b ->
 forall m p,last (sta env s j i) a j m p -> StqStaStage.member_port p ->
 trigger env s m p -> links s j i m p ->
 forall k n,(S m<=k<j)%nat -> selected env s j i k n ->
 match_va env s j k n /\ access s j i k n.
Theorem reduce init env s j:
 DutTrace.legal init env s (S j) -> PipelineStoreReport.safe env s j ->
 let i:=Slots.slot (env (S j)) in
 StqProtocol.stores (LoadHistory.key (GprOriginMatch.insn (GprOrigin.source s j i)))=true ->
 inputs env s j i -> NpcDeepStaTlbWitness.inputs env s j i.
Proof.
 intros L [_ [_ P]] i K D a b B m p A U T X k n R Y.
 destruct (D a b B m p A U T X k n R Y) as [G [M W]].
 split;[exact G|]. split;[exact M|]. intro F.
 destruct (W F) as [Z|O];[left;exact Z|].
 destruct (cached (fst(s k)) n) eqn:Z;[|right;exact (conj eq_refl O)].
 left. pose proof (DutEdge.previous _ _ _ _ L) as J.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I. fold i in I,P.
 apply (leaf_of _ _ _ _ P F).
 assert (R0:NpcDeepStaTlbRecord.origin s j i k n).
 { destruct O as [O|O];[exact O|].
 refine (NpcDeepStaTlbOwner.assigned init env s j i k n J I ltac:(lia) (proj1 Y) (proj1 (proj2 (proj2 Y))) P F _).
 split.
 - exact (NpcDeepStaTlbTag.index init env s j i a b k n J I K B ltac:(destruct A as [[A0 A1] _];lia) Y).
 - assert (H:PtwDrob.robno (fst(s j)) i=rob s j i).
   { assert (V:GprOrigin.source s j i<>0) by (intro NZ;rewrite NZ in K;discriminate).
     destruct j as [|j];[lia|].
     exact (eq_trans (GprOriginLink.row_id _ _ _ _ _ J I)
       (GprOriginLink.retained _ _ _ _ _ J (proj1 (RobPort.coordinates _ _ (RobCursor.on_trace _ _ _ _ J) I)) V)). }
   rewrite H. exact O. }
 rewrite (PtwDrobHistory.delivered _ _ _ _ _ _ _ J I R0).
 change (payload (fst(s k)) n (NpcDeepStaTlbChannel.record (fst(s k)) n)).
 destruct Y as (N&_&V&_).
 pose proof (MatchPath.earlier _ _ _ _ k J ltac:(lia)) as Lk.
 assert (T0:NpcDeepStaTlbMode.direct (fst(s k))=false) by (rewrite mode,M; exact F).
 destruct (LoadLogic.flag (fst(s k)) (ReadZero.id (PtwDport.bypass(NpcDeepStaTlbChannel.channel n)))) eqn:C.
 - destruct k as [|k];[lia|]. destruct (ExLoadMux.frame _ _ _ _ Lk) as [d [H U0]].
   destruct (NpcDeepStaTlbForward.forwarded _ _ _ H U0 N V T0 Z C) as (Q&G0&W0&X0&Y0).
   rewrite W0. exact (actual _ _ _ _ _ _ Lk Q G0 Z X0 Y0).
 - exact (from_table _ _ _ _ _ Lk ltac:(lia) N V T0 Z C).
Qed.
End NpcDeepStaTlbLookup.
