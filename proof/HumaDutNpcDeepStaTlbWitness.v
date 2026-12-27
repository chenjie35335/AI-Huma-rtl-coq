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

From Huma Require Import HumaDutNpcDeepStaTlbOwner HumaDutNpcDeepStaTlbPins
 HumaDutStqFastTypeQBPayload HumaDutStqFastTypeQBPayloadAge HumaDutNpcDeepStaTlbStore
 HumaDutGprOriginLink HumaDutGprOrigin HumaDutGprOriginMatch HumaDutRobDonePort HumaDutRobDoneCursor
 HumaDutStqProtocol HumaDutLoadHistory.

From Huma Require Import HumaDutNpcDeepStaTlbMap HumaDutNpcDeepStaTlbTag HumaDutPipelineStoreReport HumaDutSlots HumaDutStqStaStage.
Module NpcDeepStaTlbWitness.
Import NpcDeepStaTlbMap NpcDeepStaTlbStore StqFastTypeQBPayload StqFastTypeQBPayloadAge.
Definition isolated (s:nat->IFF) j i k n:=
 let q:=rob s j i in
 NpcDeepStaTlbOwner.avoids (fst(s k)) q (firstn (2-n) NpcDeepStaTlbPins.lanes) /\
 forall t,(k<t<j)%nat -> NpcDeepStaTlbOwner.avoids (fst(s t)) q NpcDeepStaTlbPins.lanes.
Definition access (s:nat->IFF) j i k n:=
 let old:=fst(s j) in let st:=fst(s k) in
 StqStaMode.direct st=StqStaMode.direct old /\
 (StqStaMode.direct old=false -> leaf old i st n \/
   (cached st n=false /\ (NpcDeepStaTlbRecord.origin s j i k n \/ isolated s j i k n))).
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
 inputs env s j i -> NpcDeepStaTlbRecord.inputs env s j i.
Proof.
 intros L [_ [_ P]] i K D a b B m p A U T X k n R Y.
 destruct (D a b B m p A U T X k n R Y) as [G [M W]].
 split;[exact G|]. split;[exact M|]. intro F.
 destruct (W F) as [Z|[C [O|O]]];[left;exact Z|right;exact (conj C O)|].
 right. split;[exact C|]. pose proof (DutEdge.previous _ _ _ _ L) as J.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I. fold i in I,P.
 refine (NpcDeepStaTlbOwner.assigned init env s j i k n J I ltac:(lia) (proj1 Y) (proj1 (proj2 (proj2 Y))) P F _).
 split.
 - exact (NpcDeepStaTlbTag.index init env s j i a b k n J I K B ltac:(destruct A as [[A0 A1] _];lia) Y).
 - assert (H:PtwDrob.robno (fst(s j)) i=rob s j i).
   { assert (V:GprOrigin.source s j i<>0) by (intro Z;rewrite Z in K;discriminate).
     destruct j as [|j];[lia|].
     exact (eq_trans (GprOriginLink.row_id _ _ _ _ _ J I)
       (GprOriginLink.retained _ _ _ _ _ J (proj1 (RobPort.coordinates _ _ (RobCursor.on_trace _ _ _ _ J) I)) V)). }
   rewrite H. exact O.
Qed.
End NpcDeepStaTlbWitness.
