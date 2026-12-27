From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutInput HumaDutRetire.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutArbKill.

From Huma Require Import HumaDutArbKill HumaDutExDiv HumaDutExDivWin.
From Huma Require Import HumaDutStqFastTypeQBHeldFeedback HumaDutStqFastTypeQBHeldFirst.

From Huma Require Import HumaDutExDivTag HumaDutExDivBus HumaDutExDivSign HumaDutExDivTrace
 HumaDutStqFastTypeQBHeldDiv HumaDutWbRobCommit.

From Huma Require Import HumaDutExDivWin.
From Huma Require Import HumaDutStqFastTypeQBHeldDivPacket HumaDutWbRobCommit.
Module NpcDeepLdIqDivide.
Import ExDiv ExDivSign ExDivTag ExDivBus.
Section Divide.
Variables c:ExDiv.lane.
Variables p:ExDivSign.path.
Variable k:ExDivTag.tags.
Hypothesis C:checks c.
Hypothesis V:ExDivTag.valid c p k.
Lemma accepted init env s j :
 DutTrace.legal init env s (S j) -> let st:=fst(s j) in let after:=fst(s(S j)) in
 sel after (busy c)=true ->
 (0<j)%nat /\ flag st PhysicalGuard.running=true /\
 ((sel st (accept c)=true /\ sel st (en c)=true /\ word after (id (rob p))=word st (id (arg (index k))) /\
    word after (id (dest p))=word st (id (arg (dest_reg k)))) \/
  (sel st (accept c)=false /\ sel st (busy c)=true /\ word after (id (rob p))=word st (id (rob p)) /\
    word after (id (dest p))=word st (id (dest p)))).
Proof.
 intros L st after B.
 destruct (ExDivTrace.timing _ _ _ _ L) as (d&H&U&R&Y).
 destruct (control _ _ H c _ _ StqFastTypeQBHeldDiv.dummy (DC.load StqFastTypeQBHeldDiv.dummy)
   (0,0) C U Y) as [_ [F [_ [Q _]]]].
 unfold ExDivTrace.st in *. fold st after in H,U,R,Y,F,Q.
 unfold sel in B. rewrite Q in B. apply andb_true_iff in B as [J D].
 pose proof (DutEdge.previous _ _ _ _ L) as L0.
 destruct (StqFastTypeQBHeldFirst.cases _ _ _ _ L0) as [[_ A]|[N A]].
 { unfold ExDivTrace.rst,flag,word in J. rewrite A in J. discriminate. }
 split;[exact N|]. split;[exact (WbRobCommit.running _ _ _ _ L0 A)|].
 rewrite J in Y. destruct V as (T&M&K&_).
 pose proof (ExDivTag.capture _ _ _ H U R Y _ _ _ _ T M ltac:(lia)) as X.
 pose proof (ExDivTag.capture _ _ _ H U R Y _ _ _ _ T K ltac:(lia)) as Z.
 unfold sel in X,Z. unfold DC.busy_d in D. rewrite <-F in D.
 destruct (flag st (id (accept c))) eqn:P.
 - left. split;[exact P|]. split;[|auto]. unfold DC.accept in F. symmetry in F.
   exact (proj1 (proj1 (andb_true_iff _ _) F)).
 - right. split;[exact P|]. split;[|auto]. cbn [orb] in D. unfold DC.live in D.
   exact (proj1 (proj1 (andb_true_iff _ _) (proj1 (proj1 (andb_true_iff _ _) D)))).
Qed.
Lemma held init env s j :
 DutTrace.legal init env s j -> (0<j)%nat -> sel (fst(s j)) (busy c)=true ->
 exists q,(0<q<j)%nat /\ sel (fst(s q)) (en c)=true /\
 word (fst(s j)) (id (rob p))=word (fst(s q)) (id (arg (index k))) /\
 word (fst(s j)) (id (dest p))=word (fst(s q)) (id (arg (dest_reg k))) /\
 sel (fst(s q)) (accept c)=true /\ (forall z,(q<z<j)%nat -> sel (fst(s z)) (accept c)=false) /\
 (forall y,(q<y<=j)%nat -> sel (fst(s y)) (busy c)=true) /\
 (forall x,(q<=x<j)%nat -> flag (fst(s x)) PhysicalGuard.running=true).
Proof.
 induction j as [|j IH];intros L J B;[lia|].
 destruct (accepted _ _ _ _ L B) as (A&R&[(M&E&X&Y)|(M&E&X&Y)]).
 - exists j. split;[lia|]. split;[exact E|]. rewrite X,Y. split;[reflexivity|]. split;[reflexivity|]. split;[exact M|]. split;[intros;lia|]. split.
   + intros y I. replace y with (S j) by lia;exact B.
   + intros x O0. replace x with j by lia;exact R.
 - destruct (IH (DutEdge.previous _ _ _ _ L) A E) as (q&Q&G&S&D&V0&V1&W&U).
   exists q. split;[lia|]. rewrite X,Y. split;[exact G|]. split;[exact S|]. split;[exact D|]. split;[exact V0|]. split;[intros z B0;destruct (Nat.eq_dec z j) as [->|N];[exact M|apply V1;lia]|]. split.
   + intros y I. destruct (Nat.eq_dec y (Datatypes.S j)) as [->|Z];[exact B|apply W;lia].
   + intros x H. destruct (Nat.eq_dec x j) as [->|N];[exact R|apply U;lia].
Qed.

End Divide.
Lemma result init env s j c a p k w : DutTrace.legal init env s j -> (0<j)%nat ->
 checks c -> ExDivTag.valid c p k -> ExDivBus.wired c p w -> ExDivWin.priority c a ->
 sel (fst(s j)) (done c)=true ->
 exists q,(0<q<j)%nat /\ sel (fst(s q)) (en c)=true /\
 read_field (fst(s j)) w 101 7=word (fst(s q)) (id (arg (index k))) /\
 read_field (fst(s j)) w 146 7=word (fst(s q)) (id (arg (dest_reg k))) /\
 sel (fst(s q)) (accept c)=true /\ (forall z,(q<z<j)%nat -> sel (fst(s z)) (accept c)=false) /\
 (forall y,(q<y<=j)%nat -> sel (fst(s y)) (busy c)=true) /\
 (forall x,(q<=x<j)%nat -> flag (fst(s x)) PhysicalGuard.running=true).
Proof.
 intros L J C V W P D.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (StqFastTypeQBHeldDivPacket.fields _ _ _ _ _ _ H W P D) as [A B]. rewrite A,B.
 refine (held c p k C V _ _ _ _ L J _).
 destruct (flag (fst(s j)) (id (busy c))) eqn:M;[exact M|].
 unfold sel in D. rewrite (StqFastTypeQBHeldDiv.spent _ _ c H C M) in D. discriminate.
Qed.

Lemma continued init env s j c a b h r :
 DutTrace.legal init env s (S j) -> checks c ->
 flag (fst(s j)) PhysicalGuard.running=true ->
 atwidth a 1 -> drives h 1 (la (op a) (op b)) ->
 drives b 1 (VExprUniOp VUniNot (op r)) ->
 drives r 1 (VExprUniOp VUniNot (op (busy_d c))) ->
 flag (fst(s j)) (id h)=true -> flag (fst(s(S j))) (id (busy c))=true.
Proof.
 intros L (_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&G&_&_&_&_&Y&_&Z) R A B D E T.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (StqFastTypeQBHeldFirst.cases _ _ _ _ P) as [F|[J F]].
 { destruct (DutInput.at_edge _ _ _ _ P) as [d [H [X W]]].
   unfold flag,word in R. rewrite (proj2 (Retire.reset_path _ _ false H (eq_trans (X _ _ _ Retire.reset_row) (proj2 F)))) in R. discriminate. }
 destruct (ExDivTrace.timing _ _ _ _ L) as (d&H&Q&_&W).
 assert (X:ExDivTrace.rst env j=true) by (unfold ExDivTrace.rst,flag,word;rewrite (proj2 F);reflexivity).
 rewrite X in W. unfold ExDivTrace.st in H,Q,W.
 pose proof (proj2 (StqFastTypeQBHeldFeedback.high _ _ H _ _ _ B A (width_of _ _ _ D) T)) as I.
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ G)) as K.
 rewrite (ReadRoute.bit_value _ _ _ _ (ArbKill.invert _ _ H _ _ _ _ _ D (ArbKill.invert _ _ H _ _ _ _ _ E K))),negb_involutive in I.
 rewrite I in K. unfold flag. rewrite (ExDiv.capture_reset _ _ H _ true _ _ _ _ 1 Q W Z Y ltac:(lia) ltac:(lia) K). reflexivity.
Qed.
End NpcDeepLdIqDivide.
