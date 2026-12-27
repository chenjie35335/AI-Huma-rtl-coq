From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutStateNextExclusive HumaDutStateNextOnehot HumaDutStateNextGrant
 HumaDutStateNextPriority HumaDutCsrPathFreeBits HumaDutRobDoneTally.
Module CsrPathIqRingRank.
Import StateNextGrant StateNextPriority RobTally.
Definition set_at z i:=Z.testbit z (Z.of_nat i).
Definition rest z i:=set_at z i && negb (set_at (firstbit z) i).
Definition check z i:=
 negb (set_at z i) || if set_at (firstbit z) i then tally (set_at z) i=?0
 else tally (set_at z) i=?tally (rest z) i+1.
Lemma cert:forallb (fun v=>forallb (check (Z.of_nat v)) (seq 0 8)) (seq 0 256)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma progress z i:0<=z<256 -> (i<8)%nat -> set_at z i=true ->
 tally (set_at z) i=if set_at (firstbit z) i then 0 else tally (rest z) i+1.
Proof.
 intros Z I H. pose proof (proj1 (forallb_forall _ _) cert (Z.to_nat z) ltac:(apply in_seq;lia)) as X.
 pose proof (proj1 (forallb_forall _ _) X i ltac:(apply in_seq;lia)) as T.
 rewrite Z2Nat.id in T by lia. unfold check in T. rewrite H in T.
 destruct (set_at (firstbit z) i);apply Z.eqb_eq;exact T.
Qed.
Lemma equal f g i:(forall j,(j<i)%nat -> f j=g j) -> tally f i=tally g i.
Proof.
 induction i;intro X;[reflexivity|]. cbn [tally]. rewrite IHi by (intros;apply X;lia). now rewrite (X i ltac:(lia)).
Qed.
Section Net.
Variables d st:State.
Hypothesis H:observed d st.
Lemma skip k i:(k<8)%nat -> (i<8)%nat -> set_at (stock st k) i=true ->
 tally (set_at (stock st O)) i=Z.of_nat k+tally (set_at (stock st k)) i.
Proof.
 induction k as [|k IH];intros K I E;[lia|]. unfold set_at in E.
 rewrite (StateNextOnehot.next d st H k i ltac:(lia) I) in E. apply andb_prop in E as [B V].
 apply negb_true_iff in V.
 destruct (StateNextExclusive.vector d st H k ltac:(lia)) as [R A].
 rewrite (IH ltac:(lia) I B),(progress _ _ R I B).
 unfold took in V. rewrite A in V. change (set_at (firstbit (stock st k)) i=false) in V. rewrite V.
 assert (X:tally (set_at (stock st (S k))) i=tally (rest (stock st k)) i).
 { apply equal. intros j J. unfold rest,set_at.
   rewrite (StateNextOnehot.next d st H k j ltac:(lia) ltac:(lia)). unfold took. now rewrite A. }
 rewrite X. lia.
Qed.
Definition ask j:=flag st (CsrPathFreeBits.req j).
Lemma requested j:(j<8)%nat -> set_at (stock st O) j=ask j.
Proof.
 intro J. pose proof (CsrPathFreeBits.seen d st false j H J) as X.
 rewrite (CsrPathFreeBits.value_at _ _ _ H) in X. exact X.
Qed.
Theorem rank i h:(i<8)%nat -> (h<8)%nat -> took st h i=true ->
 ask i=true /\ tally ask i=Z.of_nat h.
Proof.
 intros I B T. pose proof (StateNextOnehot.picked _ _ H _ _ B T) as X.
 split.
 - rewrite <-requested by lia. clear T.
   induction h as [|h IH];[exact X|]. apply IH;[lia|].
   rewrite (StateNextOnehot.next d st H h i ltac:(lia) I) in X. exact (proj1 (proj1 (andb_true_iff _ _) X)).
 - destruct (StateNextExclusive.vector d st H h B) as [R A].
   unfold took in T. rewrite A in T. change (set_at (firstbit (stock st h)) i=true) in T.
   rewrite (equal ask (set_at (stock st O)) i ltac:(intros j J;symmetry;apply requested;lia)),
     (skip _ _ B I X),(progress _ _ R I X),T. lia.
Qed.
End Net.
End CsrPathIqRingRank.
