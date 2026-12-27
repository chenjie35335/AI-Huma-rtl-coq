From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import LoadLogic ReadZero.

From Huma Require Import HumaDutBus HumaDutMatchExtract HumaDutStqFastTypeQBDSample
 HumaDutStqFastTypeQBDVersion HumaDutStqFastTypeQBOrigin HumaDutWbRobOrdinary HumaDutWbRobRetained
 HumaDutGprOriginMatch HumaDutGprIqGrant HumaDutCsrPathRowIssue HumaDutCsrPathRowLaunch
 HumaDutGprIqLayout HumaDutRobDoneEnqueue.
Import Bus MatchExtract StqFastTypeQBDSample WbRobRetained.
From Huma Require Import HumaDutNpcDeepLdIqPrf HumaDutCsrPathIqOperandMap HumaDutRobDoneDispatch.
Module CsrPathIqOperandIssue.
Import CsrPathIqOperandMap NpcDeepLdIqPrf.
Lemma lane_id b u : (u<6)%nat -> ReadZero.id (arg (lane b u))=GprIqLayout.arg u.
Proof. intros U. destruct b;do 6 (destruct u;[reflexivity|]);lia. Qed.
Definition mapped (s:nat->IFF) t m j u p :=
 let z:=WbRobOrdinary.packet s t m in let x:=GprOriginMatch.insn z in
 cut z 8 1=0 -> forall b,(b=false -> x mod 128<>55) ->
 tag (fst(s j)) b u=StqFastTypeQBDVersion.read_at (fst(s p)) m (CsrPathIqOperandMap.src x b).
Theorem issued init env s j u :
 DutTrace.legal init env s j -> (0<j)%nat -> (u<6)%nat ->
 flag (fst(s j)) (CsrPathRowLaunch.emit u)=true ->
 exists t m r p,CsrPathRowIssue.route s t m j u /\
 GprIqGrant.route s t m j (GprIqLayout.arg u) /\
 RobEnqueue.active (fst(s(S t))) m /\
 CsrPathRowIssue.tag (fst(s j)) u=RobDispatch.index (fst(s(S t))) m /\
 sampling env s (S t) m r p /\ mapped s t m j u p.
Proof.
 intros L J U E.
 destruct (CsrPathRowIssue.issued _ _ _ _ _ L J U E) as (t&m&O&G&A&X&R).
 assert (T:(S t<j)%nat) by (destruct G as (x&b&l&[Y _]&_);lia).
 destruct (StqFastTypeQBOrigin.dispatch _ _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia)) ltac:(lia) A) as (r&D&_).
 destruct (CsrPathIqOperandMap.issued _ _ _ _ _ _ _ _ L A D (fun q Q=>proj2 (proj2 (R q Q))) G) as (p&W&H).
 exists t,m,r,p. refine (conj O (conj G (conj A (conj X (conj W _))))).
 unfold mapped. cbv zeta. intros B b F.
 unfold tag,part,pick,ReadZero.t. cbn [offset key]. rewrite (lane_id b _ U).
 destruct b;[exact (H B true F)|exact (H B false F)].
Qed.
End CsrPathIqOperandIssue.
