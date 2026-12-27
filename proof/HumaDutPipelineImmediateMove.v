From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutSlots.
Import Frame.
From Huma Require Import HumaDutPriority HumaDutEdge.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutArithmetic.
From Huma Require Import HumaDutPrf.
From Huma Require Import HumaDutAddMove HumaDutStateNextInput HumaDutWbRobOwned HumaDutWbRobRetained
 HumaDutRobDonePhysical.
From Huma Require Import HumaDutStqWrite HumaDutGprOriginMatch HumaDutGprOrigin HumaDutWbRobOrdinary
 HumaDutMoveProtected HumaDutRobDonePort.
From Huma Require Import HumaDutMoveLatch HumaDutMoveRename.

From Huma Require Import HumaDutMoveHistory HumaDutPipelineOperandGrant HumaDutStqFastTypeQNoA
 HumaDutMoveRoute HumaDutCsrPathAllocation HumaDutOriginTag HumaDutCsrPathIqByVersion
 HumaDutCsrPathIqMoveDisjoint HumaDutStqFastTypeQBOrigin HumaDutStqFastTypeQBDSample
 HumaDutStqFastTypeQBDVersion HumaDutCsrPathIqOperandMap HumaDutPipelineRegisterVersion
 HumaDutWbRobOrdinary.
Module PipelineImmediateMove.
Import WbRobRetained.
Lemma same_time env s t m r p h :
 MoveLatch.window env s m t p ->
 StqFastTypeQBDSample.sampling env s (S t) m r h -> h=S p.
Proof.
 intros (D&V&T&_&H) (U&R&B&_&F&_).
 destruct (Nat.lt_trichotomy h (S p)) as [X|[X|X]];[|exact X|].
 - pose proof (proj2 (F (S p) ltac:(lia))). congruence.
 - pose proof (proj2 (H h ltac:(lia))). congruence.
Qed.
Theorem alias init env s k :
 DutTrace.legal init env s (S k) ->
 let i:=Slots.slot (env(S k)) in Priority.event (env k) (env(S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k -> Arithmetic.normal env s k i ->
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 x mod 128=19 -> MoveRoute.marker s k i=1 -> AddMove.alias s k i x.
Proof.
 intros L i E N C x Op Mark.
 split;[|exact (MoveProtected.stable _ _ _ _ _ _ L (Arithmetic.active _ _ _ _ L E)
   (or_introl (StqFastTypeQNoA.plain _ _ _ _ (DutEdge.previous _ _ _ _ L) N)))].
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 destruct (RobPhysical.event _ _ _ _ _ L E) as (I&V&_).
 set (n:=RobPhysical.index (fst(s k)) i).
 pose proof (proj1 (RobPort.coordinates _ _ V I)) as B. fold n in B.
 assert (NZ:GprOrigin.source s k i<>0) by (intro Z;unfold x in Op;rewrite Z in Op;discriminate).
 destruct (CsrPathAllocation.lifetime _ _ _ _ n K B NZ) as (t&m&A&_).
 pose proof (proj1 (proj1 A)) as T. pose proof (proj1 (proj1 (proj2 A))) as M.
 destruct (PipelineOperandGrant.packet _ _ _ _ _ t m L E A (proj1 C) ltac:(change (x mod 128<>0);lia)) as [X F].
 change (StqWrite.cut (GprOrigin.source s k i) 132 1=1) in Mark. rewrite X in Mark.
 assert (D:Prf.preg (fst(s k)) i=WbRobOwned.rename s t m).
 { destruct k;[lia|]. rewrite (OriginTag.physical _ _ _ _ _ K I),X. reflexivity. }
 rewrite D.
 pose proof (prefix _ _ _ _ t K ltac:(lia)) as U.
 pose proof (prefix _ _ _ _ (S t) K ltac:(lia)) as U1.
 destruct (MoveLatch.trace _ _ _ _ _ U M Mark) as (p & Window & Pack & Fault).
 destruct (StqFastTypeQBOrigin.dispatch _ _ _ _ _ U1 ltac:(lia) (proj1 (proj2 A))) as (r&R&_).
 destruct (StqFastTypeQBDSample.held _ _ _ _ _ _ U1 M R) as (h&W&_).
 rewrite (same_time _ _ _ _ _ _ _ Window W) in W.
 assert (O:GprOriginMatch.insn (WbRobOrdinary.packet s t m) mod 128=19) by (rewrite <- X;exact Op).
 pose proof (CsrPathIqOperandMap.address _ _ _ _ _ _ _ U1 M W ltac:(lia) F) as Key.
 rewrite <-X in Key. fold x in Key.
 destruct Window as (Y&V0&Take&Move&Hold).
 pose proof (prefix _ _ _ _ (S p) U Y) as YL.
 assert (G:StateNextInput.disabled (fst (s (S p))) m=false).
 { apply (MoveHistory.enabled _ _ _ _ _ YL M).
   - rewrite <-Pack;exact O.
   - rewrite <-Fault;exact F. }
 assert (Y0:(0<S p<=t)%nat) by lia. pose proof (MoveRename.forward _ _ _ _ _ (S p) U M (conj Y0 (conj V0 (conj Take (conj G Hold)))) Move) as Rename.
 rewrite Rename.
 destruct (CsrPathIqByVersion.lookup _ _ _ _ _ YL M) as [Addr E0].
 rewrite E0,Key. pose proof (PipelineRegisterVersion.named _ _ _ _ _ _ _ _ _ x false L E N A W) as Map.
 change (StqFastTypeQBDVersion.read_at (fst(s(S p))) m (bitSlice x 15 20)=snd (AddMove.version (fst(s k)) k i x)) in Map.
 rewrite <- Map. symmetry. apply StqFastTypeQBDVersion.prior.
 destruct (Frame.at_edge _ _ _ _ YL) as [d H].
 rewrite <- Key,<- Addr. intros j J. exact (CsrPathIqMoveDisjoint.prior _ _ H _ _ M Move J).
Qed.
End PipelineImmediateMove.
