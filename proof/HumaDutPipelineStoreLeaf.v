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
From Huma Require Import HumaDutNpc HumaDutNpcDeepStaTlbLookup HumaDutNpcDeepStaTlbClosed
 HumaDutNpcDeepStaTlbStable HumaDutPipelineStorePorts HumaDutPriority HumaDutStqFastTypeQNoA.
Module PipelineStoreLeaf.
Import NpcDeepStaTlbMap NpcDeepStaTlbStore StqFastTypeQBPayload StqFastTypeQBPayloadAge
 NpcDeepStaTlbWitness NpcDeepStaTlbRefill.
Theorem mapped init env s j:
 DutTrace.legal init env s (S j) ->
 let i:=Slots.slot (env(S j)) in let old:=fst(s j) in
 Priority.event (env j) (env(S j)) old i ->
 StqFastTypeQNoA.rv32im s j -> Npc.ty old i=6 ->
 PipelineStoreReport.safe env s j ->
 StqProtocol.stores (LoadHistory.key (GprOriginMatch.insn (GprOrigin.source s j i)))=true ->
 forall a b,span env s j i a b -> forall m p,last (sta env s j i) a j m p ->
 forall k n,(S m<=k<j)%nat -> selected env s j i k n ->
 aligned old i (fst(s k)) n.
Proof.
 intros L i old E N0 Ty [_ [_ P]] K a b B m p A k n R Y.
 pose proof (DutEdge.previous _ _ _ _ L) as Prev.
 pose proof (NpcDeepStaTlbClosed.translated _ _ _ _ _ _ _ _ _ _ _ L E
    (StqFastTypeQNoA.plain _ _ _ _ Prev N0) Ty B A R Y) as W.
 assert (M:StqStaMode.direct (fst(s k))=StqStaMode.direct old).
 { destruct B as [[C _] [[Q _] _]]. destruct A as [[Time _] _].
   exact (NpcDeepStaTlbStable.stable init env s j a k _ Prev C ltac:(lia)). }
 refine (NpcDeepStaTlbRecord.walk _ _ _ _ i k n Prev (proj1 (Slots.on_trace _ _ _ _ L))
   ltac:(lia) (proj1 Y) (proj1 (proj2 (proj2 Y))) P (conj M _)).
 intro F. destruct (W F) as [Z|O];[left;exact Z|].
 pose proof (DutEdge.previous _ _ _ _ L) as J.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I. fold i in I,P.
 assert (R0:NpcDeepStaTlbRecord.origin s j i k n).
 { destruct O as [O|O];[exact O|].
 refine (NpcDeepStaTlbOwner.assigned init env s j i k n J I ltac:(lia) (proj1 Y) (proj1 (proj2 (proj2 Y))) P F _).
 split.
 - exact (NpcDeepStaTlbTag.index init env s j i a b k n J I K B ltac:(destruct A as [[A0 A1] _];lia) Y).
 - assert (H:PtwDrob.robno (fst(s j)) i=rob s j i).
   { assert (V:GprOrigin.source s j i<>0) by (intro NZ;rewrite NZ in K;discriminate).
     clear W M. destruct j as [|j];[lia|].
     exact (eq_trans (GprOriginLink.row_id _ _ _ _ _ J I)
       (GprOriginLink.retained _ _ _ _ _ J (proj1 (RobPort.coordinates _ _ (RobCursor.on_trace _ _ _ _ J) I)) V)). }
   rewrite H. exact O. }
 destruct (cached (fst(s k)) n) eqn:Z;[left|right;exact (conj eq_refl R0)].
 apply (NpcDeepStaTlbLookup.leaf_of _ _ _ _ P F).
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
End PipelineStoreLeaf.
