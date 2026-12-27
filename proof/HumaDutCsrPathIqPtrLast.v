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
From Huma Require Import HumaDutLoadCore HumaDutEdge.
Import LoadLogic.

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutCsrPathFreeFire.

From Huma Require Import HumaDutStqFastTypeQBOrder HumaDutExDivTrace.

From Huma Require Import HumaDutGprPermit HumaDutStateNextWindow.

From Huma Require Import HumaDutCsrPathFreeFire HumaDutRobDoneTally HumaDutCsrPathFreeHead.

From Huma Require Import HumaDutStqFastTypeQBNoKill.

Import CsrPathFreeFire StqFastTypeQBOrder StateNextWindow StqFastTypeQBNoKill.
Module CsrPathIqPtrLast.
Definition stage st i:=(head st+RobTally.tally (used st) i) mod 128.
Definition barrier env (s:nat->IFF) q :=
 ExDivTrace.rst env q=false \/ (ExDivTrace.rst env q=true /\ (flag (fst(s q)) 89879=true \/
   (flag (fst(s q)) 89879=false /\ flag (fst(s q)) 236994=true))).
Definition quiet (s:nat->IFF) q b p m :=
 forall x c,(c<8)%nat -> younger q b x c -> younger x c p m -> used (fst(s x)) c=false.
Definition last env (s:nat->IFF) p m:= exists q b,
 quiet s q b p m /\ younger q b p m /\
 ((b<8)%nat /\ used (fst(s q)) b=true /\ safe env s q p /\ stage (fst(s p)) m=stage (fst(s q)) (S b) \/
   b=8%nat /\ (q<p)%nat /\ barrier env s q /\ safe env s (S q) p /\ stage (fst(s p)) m=stage (fst(s(S q))) O).
Lemma latest init env s p m:DutTrace.legal init env s p -> (0<p)%nat -> (m<=8)%nat -> last env s p m.
Proof.
 revert m. induction p as [|p IH];[intros;lia|].
 intros m L P. induction m as [|m IHm]; intro M8.
 - destruct (Bool.bool_dec (ExDivTrace.rst env p) true) as [R|R];
   [destruct (flag (fst(s p)) 89879) eqn:F;
     [|destruct (flag (fst(s p)) 236994) eqn:B]|].
   3:{ assert (U:(0<p)%nat).
       { destruct p;[|lia]. change (MatchDecodeBus.powered (env O)=true) in R.
         rewrite (GprPermit.reset0 _ _ _ _ L) in R. discriminate. }
       destruct (IH 8%nat (DutEdge.previous _ _ _ _ L) U ltac:(lia)) as (q&b&Q&Y&C).
       assert (St:stage (fst(s(S p))) O=stage (fst(s p)) 8).
       { unfold stage. rewrite (CsrPathFreeHead.step _ _ _ _ L),R. unfold CsrPathFreeHead.advance.
         rewrite F,B,Z.add_0_r,Z.mod_mod;[reflexivity|lia]. }
       assert (T:forall t,safe env s t p -> safe env s t (S p)).
       { intros t A x M. destruct (Nat.eq_dec x p) as [->|];[exact (conj R (conj F B))|apply A;lia]. }
       exists q,b. split;[intros x c I Y1 Y2;apply Q;unfold younger in *;lia|].
       split;[unfold younger in *;lia|]. rewrite St. destruct C as [(A&D&G&E)|(A&D&H&G&E)].
       - left. exact (conj A (conj D (conj (T q G) E))).
       - right. split;[assumption|]. split;[lia|]. exact (conj H (conj (T (S q) G) E)). }
   all: exists p,8%nat;split;[intros x c I Y1 Y2;unfold younger in *;lia|];split;[left;lia|];right;
     split;[reflexivity|];split;[lia|];split;[|split;[intros x M;lia|reflexivity]];
     unfold barrier;destruct (ExDivTrace.rst env p);intuition discriminate.
 - destruct (used (fst(s(S p))) m) eqn:X.
   + destruct (Nat.lt_ge_cases m 8) as [I|I].
     * exists (S p),m. split;[intros x c I0 Y1 Y2;unfold younger in *;lia|].
       split;[right;auto|]. left. split;[exact I|]. split;[exact X|]. split;[intros x M;lia|reflexivity].
     * lia.
   + destruct (IHm ltac:(lia)) as (q&b&Q&Y&C). exists q,b. split.
     * intros x c I Y1 Y2. destruct (Nat.eq_dec x (S p)) as [->|].
       -- destruct (Nat.eq_dec c m) as [->|];[exact X|apply Q;unfold younger in *;lia].
       -- apply Q;unfold younger in *;lia.
     * split;[unfold younger in *;lia|].
       replace (stage (fst(s(S p))) (S m)) with (stage (fst(s(S p))) m);[exact C|].
       unfold stage. cbn [RobTally.tally]. rewrite X,Z.add_0_r. reflexivity.
Qed.
End CsrPathIqPtrLast.
