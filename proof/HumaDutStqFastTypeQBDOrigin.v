From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero HumaDutEdge.
Import Bus ReadZero.

From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchPipe
 HumaDutMatchExtract.
From Huma Require Import HumaDutGprOrigin HumaDutGprOriginMatch.
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchPath HumaDutMatchReplay.

From Huma Require Import HumaDutStqFastTypeQOrigin.
From Huma Require Import HumaDutStqFastTypeQIssue.

From Huma Require Import HumaDutStqFastTypeQIssue.

From Huma Require Import HumaDutMatchPath.

From Huma Require Import HumaDutStqFastTypeQBPayload.

From Huma Require Import HumaDutGprOrigin HumaDutGprOriginMatch HumaDutGprOriginLink
 HumaDutStqFastTypeQOrigin.
From Huma Require Import HumaDutStqFastTypeQBWidthOrigin.

From Huma Require Import HumaDutMatchPipeEdge.

From Huma Require Import HumaDutStqFastTypeQBDSample.
From Huma Require Import HumaDutStqFastTypeQBDFloatPins HumaDutMatchPipe HumaDutMatchExtract
 HumaDutMatchDecodeBus HumaDutMatchPipeEdge HumaDutGprPositiveFields HumaDutGprPermitTree
 HumaDutGprPermitPins HumaDutStqFastTypeFault HumaDutStqFastTypeQBWidthOrigin
 HumaDutStqFastTypeQIssue HumaDutStqFastTypeReplay HumaDutGprOriginLink HumaDutGprOriginMatch
 HumaDutMatchLatch HumaDutMatchReplay.
Module StqFastTypeQBDOrigin.

Import MatchExtract MatchPipe MatchDecodeBus MatchPipeEdge StqFastTypeQBDSample StqFastTypeQBPayload.
Module Fault:=StqFastTypeFault.
Definition inst s t i:=fst (fst (MatchLatch.packet (word (MatchReplay.at_cycle s t) (in_key i)))).
Lemma hold start env s t i r p:
 DutTrace.legal start env s t -> (i<8)%nat -> sampling env s (S t) i r p ->
 inst s t i=fst (fst (queued (fst(s r)) i)) /\ Fault.wb (fst(s t)) i=Fault.db (fst(s p)) i.
Proof.
 intros L I. induction t as [|t IH];intros [B [P [R [D [U Z]]]]];[lia|].
 unfold inst, MatchReplay.at_cycle. rewrite (input_rename _ _ _ _ _ L I),(Fault.dispatch _ _ _ _ _ L I).
 destruct (Nat.eq_dec p (S t)) as [->|].
 - now rewrite P,R,Z.
 - destruct (U (S t) ltac:(lia)) as [A C]. rewrite A,C.
   rewrite (Fault.latchR _ _ _ _ _ L I).
   pose proof (MatchPipeEdge.rename _ _ _ _ _ L I) as M. unfold MatchReplay.at_cycle in M. rewrite M.
   apply IH;[now apply (DutEdge.previous _ _ _ _ L)|].
   split;[lia|]. refine (conj P (conj R (conj D (conj _ Z)))). intros k J. apply U;lia.
Qed.
Lemma fault start env s p i r:
 DutTrace.legal start env s p -> (i<8)%nat -> decode_time env s p=Some r ->
 Fault.db (fst(s p)) i=slice (fst(s r)) (Loc (queue_key i) 10) 1.
Proof.
 intros L I. induction p as [|p IH];[discriminate|].
 rewrite (Fault.latchD _ _ _ _ _ L I). cbn [decode_time]. unfold MatchReplay.at_cycle.
 destruct (powered _);[|discriminate]. destruct (take_decode _);intro H.
 - inversion H. reflexivity.
 - exact (IH (DutEdge.previous _ _ _ _ L) H).
Qed.
Theorem original start env s j i a b r p:
 DutTrace.legal start env s j -> (i<8)%nat -> span env s j i a b ->
 StqFastTypeQOrigin.kind (fst(s a)) b=6 -> sampling env s a b r p ->
 let q:=GprPermitTree.queue (GprPermitPins.port b) in let st:=fst(s r) in
 GprPositiveFields.fault st q=0 /\ pick st 5 (ReadZero.t q 43 31)=bitSlice (MatchReplay.dispatched s j i) 20 25.
Proof.
 intros L I B K W q st. pose proof (proj1 (proj2 B)) as T. pose proof (proj1 W) as V.
 destruct a as [|a];[lia|]. pose proof (proj1 (proj1 (proj2 (proj2 (proj1 B))))) as J.
 pose proof (MatchPath.earlier _ _ _ _ (S a) L ltac:(lia)) as O. pose proof (DutEdge.previous _ _ _ _ O) as P.
 pose proof (StqFastTypeQIssue.opcode _ _ _ _ _ O J K) as OP.
 rewrite (StqFastTypeQIssue.rename _ _ _ _ _ O J) in K.
 pose proof (proj1 (StqFastTypeReplay.sent _ _ _ _ _ P J)) as X.
 rewrite K,Z.eqb_refl in X. destruct (andb_prop _ _ (eq_sym X)) as [A F].
 pose proof (StqFastTypeQBWidthOrigin.packet _ _ _ _ _ _ _ L B) as E.
 assert (Y:GprOrigin.source s j i<>0).
 { rewrite E. intro Z. change (GprOriginMatch.insn (StqFastTypeQBWidthOrigin.raw s a b) mod 128=35) in OP.
   rewrite Z in OP;discriminate. }
 destruct j as [|j];[lia|]. rewrite (GprOriginLink.same_packet _ _ _ _ _ L I Y),E.
 destruct (hold _ _ _ _ _ _ _ P J W) as [Z C].
 apply Z.eqb_eq in F. change (Fault.wb (fst(s a)) b=0) in F.
 rewrite C,(fault _ _ _ p b r (MatchPath.earlier _ _ _ _ p L ltac:(lia)) J (proj1 (proj2 (proj2 (proj2 W))))) in F.
 pose proof (proj1 (StqFastTypeQBDFloatPins.each _ J)) as M. fold q in M.
 unfold GprPositiveFields.fault,pick,ReadZero.t. cbn [offset Bus.key]. rewrite M.
 split;[exact F|].
 change (cut (word st (queue_key b)) 31 5=bitSlice (inst s a b) 20 25).
 rewrite Z. symmetry. exact (nested (word st (queue_key b)) 11 32 20 5 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.
End StqFastTypeQBDOrigin.
