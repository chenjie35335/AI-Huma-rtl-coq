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

Import Bus.
From Huma Require Import HumaDutStateNextStep.
From Huma Require Import HumaDutStateNextCondition.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutRobDoneHistory.

From Huma Require Import HumaDutStateNextCondition.
From Huma Require Import HumaDutStqFastTypeQBOrder HumaDutCsrPathIqVersionWriter.
From Huma Require Import HumaDutCsrPathIqOrdered HumaDutSpecMap HumaDutStateNextCondition.
From Huma Require Import HumaDutCsrPathIqSampled HumaDutCsrPathIqVersionCurrent HumaDutStateNextStep.
Module CsrPathIqPredecessor.
Import CsrPathIqOrdered CsrPathIqVersionWriter CsrPathIqSampled CsrPathIqVersionCurrent
 StqFastTypeQBOrder StateNextStep StateNextCondition.
Definition paid env s k i r p m :=
 exists j h,younger j h k i /\ writes env s j h r p m.
Lemma none_before f i :
 (forall h,(h<i)%nat -> f h=false) -> find f (newest i)=None.
Proof. induction i;[reflexivity|]. intro A. cbn [newest find]. rewrite A by lia. apply IHi;intros;apply A;lia. Qed.
Lemma final f i h :
 (h<i)%nat -> f h=true -> (forall b,(h<b<i)%nat -> f b=false) -> find f (newest i)=Some h.
Proof.
 induction i as [|i IH];[lia|]. intros B E F. cbn [newest find].
 destruct (Nat.eq_dec h i) as [->|D];[now rewrite E|].
 rewrite F by lia. apply IH;[lia|exact E|intros;apply F;lia].
Qed.
Lemma after f i h :
 find f (newest i)=Some h -> forall b,(h<b<i)%nat -> f b=false.
Proof.
 induction i as [|i IH];[intros;lia|]. cbn [newest find].
 destruct (f i) eqn:F.
 - intros E b B. inversion E. lia.
 - intros E b B. destruct (Nat.eq_dec b i);[congruence|apply IH;auto;lia].
Qed.
Definition newest_before (s:nat->IFF) p m q u r :=
 forall v l,(l<8)%nat -> younger p m v l -> younger v l q u -> SpecMap.hit (fst(s v)) r l=false.
Definition running env k p:=forall v,(p<=v<k)%nat -> word (env v) reset_n_id=1.
Lemma latest_front init env s k i q u r p m :
 DutTrace.legal init env s k -> RobHistory.redirects env s k ->
 frontier s k i -> writer env s k i q u -> (i<=8)%nat -> 0<r<32 ->
 newest_before s p m q u r -> running env k p ->
 paid env s k i r p m -> current env s k i r p m.
Proof.
 intros L D C W I B Y R (j&h&O&A&H&E&U).
 assert (J:(j<=k)%nat) by (unfold younger in O;lia).
 assert (Pos:(0<p<j)%nat).
 { destruct U as (t&d&[[T _] _]&[P _]);lia. }
 assert (F:forall v l,younger j h v l -> younger v l k i -> (l<8)%nat ->
   hit (fst(s v)) r l=false).
 { intros v l M N K. destruct (hit (fst(s v)) r l) eqn:X;[exfalso|reflexivity].
   assert (V:(0<v<=k)%nat) by (unfold younger in M,N;pose proof (proj1 A);lia).
   pose proof (WbRobRetained.prefix _ _ _ _ v L ltac:(lia)) as P.
   destruct (witness _ _ _ _ _ _ P (proj1 V) K B X) as (b&c&[T [_ [_ Q]]]&Z).
   pose proof (earlier _ _ _ _ _ _ _ _ _ _ _ P ltac:(intros a AA;apply D;lia) M A T U Q) as M'.
   pose proof (earlier_front _ _ _ _ _ _ _ _ _ _ _ L D N T C Q W) as N'.
   pose proof Q as (a&d&[_ [[I0 _] _]]&_). specialize (Y _ _ I0 M' N'). congruence. }
 unfold current,prefix. destruct (Nat.eq_dec j k) as [->|M].
 - rewrite (final _ i h ltac:(unfold younger in O;lia) E).
   + exact U.
   + intros l V. apply F;unfold younger;lia.
 - rewrite (none_before (hit (fst(s k)) r) i ltac:(intros l V;apply F;unfold younger;lia)).
   exists j,h. split;[lia|]. split.
   + intros v V. split;[apply R;lia|]. unfold winner. apply none_before.
     intros l G. apply F;unfold younger;lia.
   + split;[apply R;lia|]. split;[|exact U]. unfold winner. apply final;[exact H|exact E|].
     intros l G. apply F;unfold younger;lia.
Qed.
Lemma latest init env s k i q u r p m :
 DutTrace.legal init env s k -> RobHistory.redirects env s k ->
 retired s k i -> writer env s k i q u -> (i<=8)%nat -> 0<r<32 ->
 newest_before s p m q u r -> running env k p ->
 paid env s k i r p m -> current env s k i r p m.
Proof. intros. eapply (latest_front init env s k i q u r p m); eauto using arrived. Qed.
End CsrPathIqPredecessor.
