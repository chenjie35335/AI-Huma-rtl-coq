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
From Huma Require Import HumaDutEdge.
Import Bus.

From Huma Require Import HumaDutStateNextLocal HumaDutMatchDecodeBus.

From Huma Require Import HumaDutExDivTrace.

From Huma Require Import HumaDutSpecSwitch.
From Huma Require Import HumaDutGprPermit.

From Huma Require Import HumaDutCsrPathIqRatFlow HumaDutCsrPathRefEdge HumaDutCsrPathRefVolume
 HumaDutCsrPathRefPins HumaDutStateNextCounterPort.
From Huma Require Import HumaDutCsrPathIqRatCount HumaDutStqFastMap HumaDutStqDataArch
 HumaDutStateNextLocal.
Module CsrPathIqRatExact.
Import CsrPathIqRatFlow CsrPathIqRatCount StateNextCounterPort.
Definition history env s k :=
 forall j,(0<j<k)%nat -> ExDivTrace.rst env j=true ->
 accurate s j /\ (forall v,0<v<128 -> CsrPathRefEdge.refs (fst(s j)) v 8<8).
Lemma reset v : 0<v<128 -> CsrPathRefPins.seed (Z.to_nat v)=tally (fun r=>r) v 32.
Proof.
 intro V. unfold CsrPathRefPins.seed. rewrite identity by lia.
 destruct (Nat.ltb_spec (Z.to_nat v) 33),(Z.leb_spec v (Z.of_nat 32));lia.
Qed.
Theorem exact_count init env s k v : DutTrace.legal init env s k ->
 (0<k)%nat -> 0<v<128 -> history env s k ->
 count (fst(s k)) v=tally (snapshot s k) v 32.
Proof.
 destruct k as [|k];[lia|]. induction k as [|k IH];intros L K V C;
 pose proof (CsrPathRefEdge.tick _ _ _ _ (Z.to_nat v) L ltac:(lia)) as T;
 rewrite Z2Nat.id in T by lia;rewrite T;pose proof (DutEdge.previous _ _ _ _ L) as P.
 - change (ExDivTrace.rst env O) with (MatchDecodeBus.powered (env O)).
   rewrite (GprPermit.reset0 _ _ _ _ P),(reset _ V). apply ext. intros r R. symmetry.
   exact (CsrPathIqRatFlow.reset_map _ _ _ r P ltac:(lia)).
 - destruct (ExDivTrace.rst env (S k)) eqn:B.
   + destruct (C (S k) ltac:(lia) B) as [A Z].
     pose proof (series s (S k) 8 v A ltac:(lia)
       (IH P ltac:(lia) V ltac:(intros j J;apply C;lia))) as F.
     unfold CsrPathRefVolume.state in F. specialize (Z _ V).
     rewrite Z.mod_small by (split;[rewrite F;apply positive|exact Z]).
     rewrite F. apply ext. intros r R. rewrite (current _ _ _ _ r P ltac:(lia)),B. reflexivity.
   + rewrite (reset _ V). apply ext. intros r R. rewrite (current _ _ _ _ r P ltac:(lia)),B. reflexivity.
Qed.
Theorem nonzero init env s k r : DutTrace.legal init env s k ->
 (0<k)%nat -> 0<r<32 -> history env s k ->
 let st:=fst(s k) in let v:=StqDataArch.tag_at st r in
 v<>0 -> count st v<>0.
Proof.
 destruct k as [|k];[lia|]. intros L K R C st v V.
 assert (U:v=snapshot s (S k) r).
 { unfold v,st. rewrite (StqFastMap.architectural _ _ _ _ _ L R),(StateNextLocal.new_tag _ _ _ _ _ L R).
   reflexivity. }
 assert (B:0<v<128).
 { assert (Z:0<=v<128).
   { rewrite U. change (0<=SpecSwitch.slice (word (fst(s k)) 281032) r<128).
     pose proof (bitSlice_bounds (7*r) (7*r+7) (word (fst(s k)) 281032)) as A.
     replace (Z.max 0 (7*r+7-7*r)) with 7 in A by lia. exact A. }
   lia. }
 unfold st. rewrite (exact_count _ _ _ _ _ L K B C).
 pose proof (proj2 (positive (snapshot s (S k)) v 32) r ltac:(lia) (eq_sym U)). lia.
Qed.
End CsrPathIqRatExact.
