From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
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
 HumaDutGprOriginMatch HumaDutGprIqGrant HumaDutCsrPathIqSrcRead HumaDutGprIqLayout
 HumaDutRobDoneEnqueue HumaDutGuard.
Import Bus MatchExtract StqFastTypeQBDSample WbRobRetained.
From Huma Require Import HumaDutNpcDeepLdIqPrf HumaDutCsrPathIqOperandMap.
From Huma Require Import HumaDutCsrPathIqOperandIssue HumaDutCsrPathIqOperandMask.
From Huma Require Import HumaDutNpcDeepLdIqNetworks HumaDutCsrPathIqOperandSent.
Module CsrPathIqOperandAlu.
Import CsrPathIqOperandIssue CsrPathIqOperandMap NpcDeepLdIqPrf.
Theorem issued init env s t m j u :
 DutTrace.legal init env s j -> (u<6)%nat -> RobEnqueue.active (fst(s(S t))) m ->
 (forall q,(S t<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true) ->
 GprIqGrant.route s t m j (GprIqLayout.arg u) ->
 let z:=WbRobOrdinary.packet s t m in let x:=GprOriginMatch.insn z in
 x mod 128=51 -> cut z 8 1=0 ->
 exists r p,sampling env s (S t) m r p /\ forall b,
 let a:=StqFastTypeQBDVersion.read_at (fst(s p)) m (CsrPathIqOperandMap.src x b) in
 tag (fst(s j)) b u=a /\ source (fst(s j)) b u=(if a=?0 then 0 else NpcDeepLdIqNetworks.read (fst(s j)) a).
Proof.
 intros L U A Run G z x Code B.
 assert (T:(S t<j)%nat) by (destruct G as (x0&b&l&[Y _]&_);lia).
 destruct (StqFastTypeQBOrigin.dispatch _ _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia)) ltac:(lia) A) as (r&D&_).
 pose proof (proj1 A) as I.
 pose proof (CsrPathIqOperandSent.both _ _ _ t _ (prefix _ _ _ _ t L ltac:(lia)) I Code B) as V. change (CsrPathIqOperandMask.decoded z=(1,1)) in V.
 destruct (CsrPathIqOperandMap.issued _ _ _ _ _ _ _ _ L A D Run G) as (p&W&H).
 exists r,p. split;[exact W|]. intro b.
 pose proof (proj2 (proj2 (CsrPathIqSrcRead.issued _ _ _ _ _ _ _ L I Run G))) as [F1 F2].
 pose proof (CsrPathIqOperandMask.sent _ _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia)) I) as Z.
 fold z in Z. rewrite V in Z.
 assert (Wb:part (fst(s j)) (lane b u) (vbit b) 1=1).
 { unfold part,pick,ReadZero.t. cbn [offset key]. rewrite (lane_id b _ U).
   destruct b;[exact (eq_trans F2 (f_equal (@snd BinNums.Z BinNums.Z) Z))|exact (eq_trans F1 (f_equal (@fst BinNums.Z BinNums.Z) Z))]. }
 assert (Y:tag (fst(s j)) b u=StqFastTypeQBDVersion.read_at (fst(s p)) m (CsrPathIqOperandMap.src x b)).
 { unfold tag,part,pick,ReadZero.t. cbn [offset key]. rewrite (lane_id b _ U).
   fold z x in H. destruct b;[exact (H B true ltac:(discriminate))|exact (H B false ltac:(change (false=false -> x mod 128<>55);lia))]. }
 split;[exact Y|]. destruct (Frame.at_edge _ _ _ _ L) as [d Ob].
 rewrite (NpcDeepLdIqNetworks.data _ _ _ _ Ob U). unfold skip. rewrite Wb,Y. reflexivity.
Qed.
End CsrPathIqOperandAlu.
