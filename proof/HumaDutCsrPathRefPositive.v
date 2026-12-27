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
From Huma Require Import HumaDutDest HumaDutPrf.

From Huma Require Import HumaDutReclaim.

From Huma Require Import HumaDutStateNextCounterPort HumaDutStateNextReusedTag
 HumaDutStateNextPushIndex.

From Huma Require Import HumaDutCsrPathRefEdge HumaDutStateNextPushPayload HumaDutCsrPathFreeClaim.
From Huma Require Import HumaDutCsrPathRefVolume.

Module CsrPathRefPositive.
Import CsrPathRefEdge StateNextPushPayload StateNextPushIndex CsrPathFreeClaim.
Definition score x:=Z.b2z (0<?x).
Fixpoint volume (f:Z->Z) n :=
 match n with O=>0 | S j=>volume f j+score (f (Z.of_nat j)) end.
Definition state:=CsrPathRefVolume.state.
Definition mass st i:=volume (state st i) 128.
Lemma rise x:score (x+1)=score x+Z.b2z (x=?0).
Proof. unfold score. destruct (Z.ltb_spec 0 (x+1)),(Z.ltb_spec 0 x),(Z.eqb_spec x 0);cbn [Z.b2z];lia. Qed.
Lemma drop x:score (x-1)=score x-Z.b2z (x-1=?0).
Proof. pose proof (rise (x-1)) as E. replace (x-1+1) with x in E by lia. lia. Qed.
Lemma adjust f x delta n:0<=x ->
 volume (fun v=>f v + (if x=?v then delta else 0)) n =
 volume f n + (if x<?Z.of_nat n then score (f x+delta)-score (f x) else 0).
Proof.
 intro X. induction n as [|n IH];[cbn [volume];rewrite (proj2 (Z.ltb_ge x (Z.of_nat O)) ltac:(lia));lia|].
 cbn [volume]. rewrite IH. destruct (Z.eqb_spec x (Z.of_nat n)) as [E|E].
 - rewrite <-E. destruct (Z.ltb_spec x x),(Z.ltb_spec x (Z.of_nat (S n)));lia.
 - rewrite Z.add_0_r. destruct (Z.ltb_spec x (Z.of_nat n)),(Z.ltb_spec x (Z.of_nat (S n)));lia.
Qed.
Lemma mono f g n:(forall v,0<=v<Z.of_nat n -> score (f v)<=score (g v)) -> volume f n<=volume g n.
Proof.
 induction n;intro E;[reflexivity|]. cbn [volume].
 pose proof (E (Z.of_nat n) ltac:(lia)).
 specialize (IHn ltac:(intros;apply E;lia)). lia.
Qed.
Lemma bounded f n:volume f n<=Z.of_nat n.
Proof.
 induction n;[reflexivity|]. cbn [volume]. unfold score. destruct (0<?f (Z.of_nat n));cbn [Z.b2z];lia.
Qed.
Lemma start_mass st:mass st O<=128.
Proof. exact (bounded _ 128). Qed.
Local Opaque volume.
Lemma change_slot init env s j i:DutTrace.legal init env s j -> (i<8)%nat ->
 let st:=fst(s j) in (alloc st i=true -> refs st (Prf.preg st i) i=0) ->
 mass st i+Z.b2z (alloc st i)<=mass st (S i)+Z.b2z (frees st i).
Proof.
 intros L I st F. unfold mass. destruct (Reclaim.enabled st i) eqn:E.
 2:{ assert (Z:volume (state st i) 128<=volume (state st (S i)) 128).
     { apply mono. intros v V. unfold state. rewrite CsrPathRefVolume.step,E.
       rewrite Z.add_0_r,Z.add_0_r. reflexivity. }
     unfold alloc. rewrite E. destruct (frees st i);cbn [andb Z.b2z];lia. }
 set (x:=Prf.preg st i). set (y:=released st i).
 assert (X:0<=x<128) by exact (bitSlice_bounds 95 102 (word st (Dest.row i))).
 assert (Y:0<=y<128) by exact (bitSlice_bounds 88 95 (word st (Dest.row i))).
 set (g:=fun v=>state st i v+(if x=?v then 1 else 0)).
 assert (V:forall v,state st (S i) v=g v+(if y=?v then -1 else 0)).
 { intro v. unfold state. rewrite CsrPathRefVolume.step,E. reflexivity. }
 assert (P:volume (fun v=>g v+(if y=?v then -1 else 0)) 128<=volume (state st (S i)) 128)
   by (apply mono;intros;rewrite V;reflexivity).
 rewrite (adjust g y (-1) _ ltac:(lia)),(proj2 (Z.ltb_lt y (Z.of_nat 128)) ltac:(lia)) in P.
 assert (T:volume g 128=volume (state st i) 128+(score (state st i x+1)-score (state st i x))).
 { unfold g. rewrite adjust by lia. rewrite (proj2 (Z.ltb_lt x (Z.of_nat 128)) ltac:(lia)). reflexivity. }
 rewrite T,rise in P. replace (g y+ -1) with (g y-1) in P by lia. rewrite drop in P.
 assert (A:alloc st i=true -> state st i x=0) by exact F.
 assert (B:g y-1=0 -> frees st i=true).
 { intro H. apply (proj2 (StateNextReusedTag.on_trace _ _ _ _ _ L I)).
   split;[exact E|]. change (StateNextCounterPort.count st y + StateNextReusedTag.changes st true y (S i)
     = StateNextReusedTag.changes st false y (S i)).
   specialize (V y). rewrite Z.eqb_refl in V. unfold state,CsrPathRefVolume.state,refs in V. lia. }
 destruct (Z.eqb_spec (state st i x) 0),(Z.eqb_spec (g y-1) 0);
 destruct (alloc st i),(frees st i);cbn [Z.b2z] in *;intuition lia.
Qed.
End CsrPathRefPositive.
