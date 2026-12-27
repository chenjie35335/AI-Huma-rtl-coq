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


From Huma Require Import HumaDutBus HumaDutFrame HumaDutEdge HumaDutLoadCore HumaDutCsrNormalBuffer
 HumaDutCsrNormalHistory HumaDutCsrPathStep HumaDutCsrPathCommand HumaDutCsrPathTerminal
 HumaDutWbRobRetained HumaDutRobDoneSpan LatestVisibleWrite.
Import Bus LoadLogic CsrPathCommand.

Module PipelineSeipOrigin.
Definition data ex:=Z.testbit (CsrNormalBuffer.src ex) 9.
Definition drives ex:=
 let mode:=CsrNormalBuffer.op ex in
 negb ((mode=?2)||(mode=?3)) || data ex.
Definition write ex:= negb (CsrNormalBuffer.op ex=?3) && data ex.
Definition effective s t:= accepts s t 0x344 && drives (CsrNormalHistory.packet s t).
Definition selects (env:nat->State) s t b:=
 (flag (env t) 2=false /\ b=false) \/
 (flag (env t) 2=true /\ flag (env t) 6=true /\ b=flag (env t) 5) \/
 (flag (env t) 2=true /\ flag (env t) 6=false /\ effective s t=true /\
  b=write (CsrNormalHistory.packet s t)).
Definition silent (env:nat->State) s t:=
 flag (env t) 2=true /\ flag (env t) 6=false /\ effective s t=false.
Definition origin env s j t b:=(t<j)%nat /\ selects env s t b /\
 forall u,(t<u<j)%nat -> silent env s u.
Lemma command_bit ex:command ex=if drives ex then Some (write ex) else None.
Proof.
 unfold command,drives,write,data.
 destruct (CsrNormalBuffer.op ex=?2) eqn:A,(CsrNormalBuffer.op ex=?3) eqn:B,
  (Z.testbit (CsrNormalBuffer.src ex) 9);try reflexivity;apply Z.eqb_eq in A,B;lia.
Qed.
Lemma line env s t:
 event env s t=
 if flag (env t) 2 then
  if flag (env t) 6 then Some (flag (env t) 5)
  else if effective s t then Some (write (CsrNormalHistory.packet s t)) else None
 else Some false.
Proof.
 unfold event,effective. rewrite command_bit.
 destruct (accepts s t 0x344);reflexivity.
Qed.
Lemma sampled env s t b:event env s t=Some b <-> selects env s t b.
Proof.
 rewrite line. unfold selects.
 destruct (flag (env t) 2),(flag (env t) 6),(effective s t);split;intros H;
  repeat match goal with H:_ \/ _ |- _ => destruct H | H:_ /\ _ |- _ => destruct H end;
  intuition congruence.
Qed.
Lemma untouched env s t:event env s t=None <-> silent env s t.
Proof.
 rewrite line. unfold silent.
 destruct (flag (env t) 2),(flag (env t) 6),(effective s t);intuition congruence.
Qed.
Lemma step env s t:previous env s (S t)=apply_bit (event env s t) (previous env s t).
Proof. unfold previous. cbn [newest latest]. destruct (event env s t);reflexivity. Qed.
Lemma replay env s j t b:origin env s j t b -> previous env s j=b.
Proof.
 induction j as [|j IH];intros [T [W U]];[lia|]. rewrite step.
 destruct (Nat.eq_dec t j) as [->|D].
 - rewrite (proj2 (sampled _ _ _ _) W). reflexivity.
 - rewrite (proj2 (untouched _ _ _) (U j ltac:(lia))). apply IH.
   split;[lia|]. split;[exact W|intros;apply U;lia].
Qed.
Lemma found init env s j : DutTrace.legal init env s j -> (0<j)%nat ->
 exists t,origin env s j t (previous env s j).
Proof.
 induction j as [|j IH];intros L J;[lia|]. rewrite step.
 destruct (event env s j) as [b|] eqn:E.
 - exists j. split;[lia|]. split;[exact (proj1 (sampled _ _ _ _) E)|intros;lia].
 - pose proof (proj1 (untouched _ _ _) E) as D. pose proof (DutEdge.previous _ _ _ _ L) as K.
   assert (P:(0<j)%nat).
   { destruct j;[|lia]. pose proof (CsrPathStep.first _ _ _ K). destruct D. congruence. }
   destruct (IH K P) as (t&T&W&U). exists t. split;[lia|]. split;[exact W|].
   intros u R. destruct (Nat.eq_dec u j) as [->|Z];[exact D|apply U;lia].
Qed.
Theorem physical init env s j b:
 DutTrace.legal init env s j -> (0<j)%nat ->
 (Z.testbit (word (fst(s j)) 235487) 9=b <-> exists t,origin env s j t b).
Proof.
 intros L P. destruct j as [|j];[lia|]. rewrite (CsrPathCommand.history _ _ _ _ L).
 split;[intros <-;exact (found _ _ _ _ L P)|intros [t R];exact (replay _ _ _ _ _ R)].
Qed.
Lemma unique env s j t u b c:origin env s j t b -> origin env s j u c -> t=u /\ b=c.
Proof.
 intros H G. split;[|rewrite <- (replay _ _ _ _ _ H),<- (replay _ _ _ _ _ G);reflexivity].
 destruct H as (T&A&F),G as (U&B&K).
 destruct (Nat.lt_trichotomy t u) as [Z|[Z|Z]];[|exact Z|].
 - apply sampled in B. rewrite (proj2 (untouched _ _ _) (F u ltac:(lia))) in B. discriminate.
 - apply sampled in A. rewrite (proj2 (untouched _ _ _) (K t ltac:(lia))) in A. discriminate.
Qed.
End PipelineSeipOrigin.
