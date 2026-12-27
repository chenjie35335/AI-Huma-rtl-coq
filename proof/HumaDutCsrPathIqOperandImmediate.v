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

From Huma Require Import HumaDutBus HumaDutMatchExtract HumaDutMatchDecodeBus HumaDutMatchLatch
 HumaDutStqFastTypeQBDSample HumaDutStqFastTypeQBDVersion HumaDutStqFastTypeQBOrigin
 HumaDutWbRobOrdinary HumaDutWbRobRetained HumaDutGprOriginMatch HumaDutMoveFlow HumaDutGprIqGrant
 HumaDutCsrPathIqByIssue HumaDutCsrPathIqByVersion HumaDutCsrPathIqFpFlow HumaDutCsrPathIqSrcRead
 HumaDutGprIqLayout HumaDutRobDoneEnqueue HumaDutGuard.
Import Bus MatchExtract MatchDecodeBus StqFastTypeQBDSample WbRobRetained.
From Huma Require Import HumaDutNpcDeepLdIqPrf HumaDutCsrPathIqOperandMap.
From Huma Require Import HumaDutCsrPathIqOperandIssue HumaDutCsrPathIqOperandMask.
From Huma Require Import HumaDutNpcDeepLdIqNetworks HumaDutCsrPathIqOperandImmSent HumaDutCsrPathIqOperandImmOp HumaDutCsrPathIqOperandLui.
Module CsrPathIqOperandImmediate.
Import CsrPathIqOperandIssue CsrPathIqOperandMap NpcDeepLdIqPrf CsrPathIqOperandImmOp.
Lemma lui init env s t m r p:
 DutTrace.legal init env s (S t) -> (m<8)%nat -> sampling env s (S t) m r p ->
 let z:=WbRobOrdinary.packet s t m in
 GprOriginMatch.insn z mod 128=55 -> cut z 8 1=0 ->
 MoveFlow.db (fst(s p)) m=0.
Proof.
 intros L I W z O B. pose proof (proj1 W) as N. destruct p;[lia|].
 destruct (CsrPathIqByIssue.held _ _ _ _ _ _ _ L I W) as (_&D&E).
 change (F.wb (fst(s t)) m=0) in B. rewrite E in B.
 assert (Y:GprOriginMatch.insn z=fst (fst (decoded (fst(s(S p))) m))).
 { change (fst (fst (MatchLatch.packet z))=fst (fst (decoded (fst(s(S p))) m))). now rewrite <-D. }
 rewrite Y in O. exact (CsrPathIqOperandLui.decoded_ok _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S p) L ltac:(lia)) I O B).
Qed.

Definition register x:=if x mod 128=?55 then 0 else bitSlice x 15 20.
Theorem issued init env s t m j u :
 DutTrace.legal init env s j -> (u<6)%nat -> RobEnqueue.active (fst(s(S t))) m ->
 (forall q,(S t<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true) ->
 GprIqGrant.route s t m j (GprIqLayout.arg u) ->
 let z:=WbRobOrdinary.packet s t m in let x:=GprOriginMatch.insn z in
 supported (x mod 128) -> cut z 8 1=0 ->
 exists r p,sampling env s (S t) m r p /\
 let a:=StqFastTypeQBDVersion.read_at (fst(s p)) m (register x) in
 tag (fst(s j)) false u=a /\ source (fst(s j)) true u=0 /\
 source (fst(s j)) false u=(if (x mod 128=?23)||(a=?0) then 0 else NpcDeepLdIqNetworks.read (fst(s j)) a).
Proof.
 intros L U A Run G z x Code B.
 assert (T:(S t<j)%nat) by (destruct G as (x0&b&l&[Y _]&_);lia).
 pose proof (prefix _ _ _ _ (S t) L ltac:(lia)) as P.
 destruct (StqFastTypeQBOrigin.dispatch _ _ _ _ _ P ltac:(lia) A) as (r&D&_).
 pose proof (proj1 A) as I.
 pose proof (CsrPathIqOperandImmSent.both _ _ _ t _ (prefix _ _ _ _ t L ltac:(lia)) I Code B) as V.
 change (CsrPathIqOperandMask.decoded z=(Z.b2z (live (x mod 128)),0)) in V.
 destruct (held _ _ _ _ _ _ P I D) as (p&W&Y).
 exists r,p. split;[exact W|].
 pose proof (proj2 (proj2 (CsrPathIqSrcRead.issued _ _ _ _ _ _ _ L I Run G))) as [F1 F2].
 pose proof (CsrPathIqOperandMask.sent _ _ _ _ _ P I) as Z.
 fold z in Z. rewrite V in Z.
 assert (W1:part (fst(s j)) (lane false u) (vbit false) 1=Z.b2z (live (x mod 128))).
 { unfold part,pick,ReadZero.t. cbn [offset key]. rewrite (lane_id false _ U). exact (eq_trans F1 (f_equal (@fst BinNums.Z BinNums.Z) Z)). }
 assert (W2:part (fst(s j)) (lane true u) (vbit true) 1=0).
 { unfold part,pick,ReadZero.t. cbn [offset key]. rewrite (lane_id true _ U). exact (eq_trans F2 (f_equal (@snd BinNums.Z BinNums.Z) Z)). }
 assert (K: MoveFlow.db (fst(s p)) m=register x).
 { unfold register. destruct (x mod 128=?55) eqn:Q.
   - apply Z.eqb_eq in Q. exact (lui _ _ _ _ _ _ _ P I W Q B).
   - apply Z.eqb_neq in Q. exact (CsrPathIqOperandMap.address _ _ _ _ _ _ _ P I W Q B). }
 assert (Y1:tag (fst(s j)) false u=StqFastTypeQBDVersion.read_at (fst(s p)) m (register x)).
 { unfold tag,part,pick,ReadZero.t. cbn [offset key]. rewrite (lane_id false _ U).
   change (cut (word (fst(s j)) (GprIqLayout.arg u)) 151 7=StqFastTypeQBDVersion.read_at (fst(s p)) m (register x)).
   rewrite (CsrPathIqByIssue.issued _ _ _ _ _ _ _ _ _ L A W Run G),K.
   pose proof (proj1 W) as R. destruct p as [|p];[lia|].
   pose proof (CsrPathIqFpFlow.decoded _ _ _ _ _ CsrPathIqFpFlow.A (prefix _ _ _ _ (S p) L ltac:(lia)) I) as No.
   unfold CsrPathIqByVersion.floating. cbn [CsrPathIqFpFlow.dec] in No. rewrite No. reflexivity. }
 split;[exact Y1|]. destruct (Frame.at_edge _ _ _ _ L) as [d Ob].
 rewrite (NpcDeepLdIqNetworks.data _ _ true _ Ob U),(NpcDeepLdIqNetworks.data _ _ false _ Ob U).
 unfold skip. rewrite W1,W2,Y1.
 assert (J:(Z.b2z (live (x mod 128))=?0)=(x mod 128=?23)) by (destruct Code as [->|[->| ->]];reflexivity).
 rewrite J. split;reflexivity.
Qed.
Theorem upper init env s t m j u :
 DutTrace.legal init env s j -> (u<6)%nat -> RobEnqueue.active (fst(s(S t))) m ->
 (forall q,(S t<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true) ->
 GprIqGrant.route s t m j (GprIqLayout.arg u) ->
 let z:=WbRobOrdinary.packet s t m in let x:=GprOriginMatch.insn z in
 (x mod 128=23 \/ x mod 128=55) -> cut z 8 1=0 ->
 source (fst(s j)) false u=0 /\ source (fst(s j)) true u=0.
Proof.
 intros L U A Run G z x O B.
 destruct (issued _ _ _ _ _ _ _ L U A Run G (or_intror O) B) as (r&p&W&_&Y&X).
 fold z x in X. split;[rewrite X|exact Y].
 destruct O as [D|D].
 - now rewrite D.
 - pose proof (proj1 W) as P. assert (T:(S t<j)%nat) by (destruct G as (x0&b&l&[Y0 _]&_);lia).
   unfold register. rewrite D. cbn [Z.eqb Pos.eqb].
   rewrite (StqFastTypeQBDVersion.zero _ _ _ p m (prefix _ _ _ _ p L ltac:(lia)) ltac:(lia) (proj1 A)).
   reflexivity.
Qed.
End CsrPathIqOperandImmediate.
