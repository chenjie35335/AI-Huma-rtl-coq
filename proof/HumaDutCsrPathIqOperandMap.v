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
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutBus HumaDutMatchExtract HumaDutMatchDecodeBus HumaDutMatchLatch
 HumaDutMatchPipeEdge HumaDutStqFastTypeQBDSample HumaDutStqFastTypeQBDVersion
 HumaDutStqFastTypeQBDTag HumaDutStqFastTypeFault HumaDutWbRobOrdinary HumaDutWbRobRetained
 HumaDutGprOriginMatch HumaDutMoveFlow HumaDutGprIqGrant HumaDutCsrPathIqOperandOne
 HumaDutCsrPathIqOperandTwo HumaDutCsrPathIqByIssue HumaDutCsrPathIqByVersion HumaDutCsrPathIqFpFlow
 HumaDutCsrPathIqSrcRead HumaDutGprIqLayout HumaDutRobDoneEnqueue HumaDutGuard.
Import Bus MatchExtract MatchDecodeBus StqFastTypeQBDSample WbRobRetained.
Module CsrPathIqOperandMap.
Module F:=StqFastTypeFault.
Lemma address init env s t m r p:
 DutTrace.legal init env s (S t) -> (m<8)%nat -> sampling env s (S t) m r p ->
 let z:=WbRobOrdinary.packet s t m in
 GprOriginMatch.insn z mod 128<>55 -> cut z 8 1=0 ->
 MoveFlow.db (fst(s p)) m=bitSlice (GprOriginMatch.insn z) 15 20.
Proof.
 intros L I W z O B. pose proof (proj1 W) as N. destruct p;[lia|].
 destruct (CsrPathIqByIssue.held _ _ _ _ _ _ _ L I W) as (_&D&E).
 change (F.wb (fst(s t)) m=0) in B. rewrite E in B.
 assert (Y:GprOriginMatch.insn z=fst (fst (decoded (fst(s(S p))) m))).
 { change (fst (fst (MatchLatch.packet z))=fst (fst (decoded (fst(s(S p))) m))). now rewrite <-D. }
 rewrite Y in O |- *. exact (CsrPathIqOperandOne.decoded_ok _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S p) L ltac:(lia)) I O B).
Qed.

Definition src (x:Z) (b:bool):=if b then bitSlice x 20 25 else bitSlice x 15 20.
From Huma Require Import HumaDutEdge HumaDutCapture HumaDutCsrPathIqRs1.
(* Both issue queues carry the same source tags. Their enable pins differ. *)
Lemma tags init env s t m r packet :
 DutTrace.legal init env s (S t) -> RobEnqueue.active (fst(s(S t))) m ->
 MatchPipeEdge.rename_time env s (S t)=Some r ->
 cut packet 151 7=word (fst(s(S t))) (CsrPathIqRs1.ren m) ->
 cut packet 144 7=word (fst(s(S t))) (StqFastTypeQBDTag.operand m) ->
 exists p,sampling env s (S t) m r p /\
 let z:=WbRobOrdinary.packet s t m in let x:=GprOriginMatch.insn z in
 cut z 8 1=0 -> forall b,(b=false -> x mod 128<>55) ->
 cut packet (if b then 144 else 151) 7=StqFastTypeQBDVersion.read_at (fst(s p)) m (src x b).
Proof.
 intros U A D One Two. pose proof (proj1 A) as I.
 destruct (held _ _ _ _ _ _ U I D) as (p&W&Y).
 exists p. split;[exact W|]. cbv zeta. set (z:=WbRobOrdinary.packet s t m). set (x:=GprOriginMatch.insn z). intros B b O.
 pose proof (proj1 W) as T. destruct p as [|p];[lia|].
 pose proof (prefix _ _ _ _ (S p) U ltac:(lia)) as P.
 destruct b.
 -    pose proof (proj1 (CsrPathIqOperandTwo.decoded _ _ _ _ _ _ _ U I W B)) as Z. fold z x in Z.
   pose proof (bitSlice_bounds 20 25 x) as V. change (0<=bitSlice x 20 25<32) in V.
   rewrite Two. unfold StqFastTypeQBDTag.tag in Y.
   rewrite Y,(StqFastTypeQBDVersion.version _ _ _ _ _ _ _ U A W ltac:(rewrite Z;lia)),Z.
   pose proof (CsrPathIqFpFlow.decoded _ _ _ _ _ CsrPathIqFpFlow.B P I) as No. cbn [CsrPathIqFpFlow.dec] in No. rewrite No. reflexivity.
 - destruct (DutEdge.at_edge _ _ _ _ U) as [d [H Up]].
   assert (Eq:word (fst(s(S t))) (CsrPathIqRs1.ren m)=CsrPathIqRs1.db (fst(s(S p))) m).
   { exact (eq_trans (Capture.capture _ _ _ H Up _ _ _ (proj2 (proj2 (CsrPathIqRs1.layout _ I))))
       (proj1 (CsrPathIqByIssue.held _ _ _ _ _ _ _ U I W))). }
   rewrite One,Eq,(CsrPathIqByVersion.version _ _ _ _ _ _ _ U A W),(address _ _ _ _ _ _ _ U I W (O eq_refl) B).
   unfold CsrPathIqByVersion.floating.
   pose proof (CsrPathIqFpFlow.decoded _ _ _ _ _ CsrPathIqFpFlow.A P I) as No. cbn [CsrPathIqFpFlow.dec] in No. rewrite No. reflexivity.
Qed.
Definition names (s:nat->IFF) t m j l p :=
 let z:=WbRobOrdinary.packet s t m in let x:=GprOriginMatch.insn z in
 cut z 8 1=0 -> forall b,(b=false -> x mod 128<>55) ->
 cut (word (fst(s j)) (GprIqLayout.arg l)) (if b then 144 else 151) 7=
 StqFastTypeQBDVersion.read_at (fst(s p)) m (src x b).
Lemma issued init env s t m j l r:
 DutTrace.legal init env s j -> RobEnqueue.active (fst(s(S t))) m ->
 MatchPipeEdge.rename_time env s (S t)=Some r ->
 (forall q,(S t<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true) ->
 GprIqGrant.route s t m j (GprIqLayout.arg l) ->
 exists p,sampling env s (S t) m r p /\ names s t m j l p.
Proof.
 intros L A D R G. pose proof (proj1 A) as I.
 assert (J:(S t<j)%nat) by (destruct G as (x&b&u&[T _]&_);lia).
 pose proof (prefix _ _ _ _ (S t) L ltac:(lia)) as U.
 destruct (CsrPathIqSrcRead.issued _ _ _ _ _ _ _ L I R G) as [X [Y _]].
 exact (tags _ _ _ _ _ _ _ U A D X Y).
Qed.
End CsrPathIqOperandMap.
