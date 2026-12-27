From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSelect HumaDutPc.
Import Frame Bus PhysicalPc.
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutLoadCore.

Import LoadLogic.

From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutStateNextInput HumaDutMatchDecodeBus.
From Huma Require Import HumaDutMatchPipeEdge HumaDutStqWrite HumaDutWbRobOrdinary.
From Huma Require Import HumaDutStateNextFresh HumaDutGprPermitFlow HumaDutGprPositiveFlow.
From Huma Require Import HumaDutMatchFtqLogic HumaDutCsrPathOldFlow HumaDutCsrPathFreeOrigin.
Module CsrPathOldLaunch.
Import Select ReadZero MatchDecodeBus StateNextInput CsrPathOldFlow.
Definition links:=[
 [L 182966 270 313;L 177729 269 162;L 177547 0 475;L 177689 130 85;L 203255 268 349];
 [L 182986 513 215;L 178402 511 142;L 178021 107 157;L 178103 509 103;L 203354 268 351];
 [L 182997 517 323;L 179011 513 218;L 178579 107 236;L 178689 511 145;L 203459 268 353];
 [L 183030 519 145;L 179685 517 326;L 179276 107 270;L 179358 513 221;L 203564 268 355];
 [L 183052 521 266;L 180402 519 148;L 179984 107 301;L 180055 517 329;L 203667 268 357];
 [L 183080 523 188;L 181139 521 269;L 180721 107 329;L 180793 519 151;L 203769 268 359];
 [L 183105 524 351;L 181899 523 191;L 181478 107 354;L 181556 521 272;L 203874 268 361];
 [L 183120 525 268;L 182686 524 354;L 182269 107 376;L 182356 523 194;L 203979 268 363]].
Definition pin i j:=nth j (nth i links []) (L 0 0 0).
Definition hit st i:=flag st (id (pin i 2)).
Definition bypass st i:=word st (id (pin i 3)).
Definition prior st i:=word st (id (pin i 4)).
Definition old st i:=if hit st i then bypass st i else prior st i.
Lemma wires i:(i<8)%nat ->
 let f:=pin i in id (f 0%nat)=CsrPathOldFlow.raw i /\
 drives (f 0%nat) 7 (VExprCond (op (StateNextFresh.fp (StateNextFresh.port i))) (RV.lit 7 0) (op (f 1%nat))) /\
 drives (f 1%nat) 7 (VExprCond (op (f 2%nat)) (op (f 3%nat)) (op (f 4%nat))) /\
 atwidth (f 2%nat) 1 /\ atwidth (f 3%nat) 7 /\ atwidth (f 4%nat) 7.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor|]);lia. Qed.
Lemma mux d st i:observed d st -> (i<8)%nat -> disabled st i=false -> db st i=old st i.
Proof.
 intros H I N. destruct (wires _ I) as (E&A&B&C&D&F).
 pose proof (LoadLogic.mux _ _ H _ _ _ 7 _ _ _ _ _ _ B ltac:(lia) (tap_bit _ _ H _ _ _ C)
  (PhysicalPc.get _ _ H _ _ _ _ D) (PhysicalPc.get _ _ H _ _ _ _ F)) as K.
 assert (O:good d st 7 (RV.lit 7 0) 0) by (split;[lia|reflexivity]).
 pose proof (LoadLogic.mux _ _ H _ _ _ 7 _ _ _ _ _ _ A ltac:(lia)
  (tap_bit _ _ H _ _ _ (proj1 (StateNextInput.ports_ok _ I))) O K) as Z.
 fold (disabled st i) in Z. rewrite N in Z. cbv beta iota in Z.
 change (StqWrite.cut (word st (CsrPathOldFlow.raw i)) 0 7=old st i).
 rewrite StqWrite.cut_zero by lia. rewrite <-E,(MatchFtqBus.same _ _ _ _ _ Z).
 exact (Z.mod_small _ _ (proj1 Z)).
Qed.
Definition window env (s:nat->IFF) t m p :=
 (0<p<=t)%nat /\ powered (env p)=true /\ take_rename (fst(s p))=true /\
 GprPermitFlow.db (fst(s p)) m=1 /\ disabled (fst(s p)) m=false /\
 forall k,(p<k<=t)%nat -> powered (env k)=true /\ take_rename (fst(s k))=false.
Lemma trace init env s t m :
 DutTrace.legal init env s t -> (m<8)%nat -> let z:=WbRobOrdinary.packet s t m in
 StqWrite.cut z 108 1=1 -> StqWrite.cut z 131 1<>1 ->
 exists p, window env s t m p /\ StqWrite.cut z 133 7=old (fst(s p)) m.
Proof.
 intros L I. induction t as [|t IH];intros z E F;
 match type of L with DutTrace.legal _ _ _ ?j => change (GprPermitFlow.wb (fst(s j)) m=1) in E end;
 rewrite (GprPermitFlow.dispatch _ _ _ _ _ L I) in E.
 - rewrite (MatchPipeEdge.begin_reset _ _ _ _ L) in E. discriminate.
 - change (GprPositiveFlow.wb GprPositiveFlow.Fp (fst(s(S t))) m<>1) in F.
   change (exists p,window env s (S t) m p /\ wb (fst(s(S t))) m=old (fst(s p)) m).
   rewrite (GprPositiveFlow.dispatch _ _ _ _ _ _ L I) in F.
   rewrite (CsrPathOldFlow.dispatch _ _ _ _ _ L I).
   destruct (powered (env (S t))) eqn:R;[|discriminate].
   destruct (take_rename (fst(s(S t)))) eqn:Q.
   + destruct (Frame.at_edge _ _ _ _ L) as [d H]. pose proof (CsrPathFreeOrigin.fp _ _ _ H I F) as D.
     exists (S t). split;[|exact (mux _ _ _ H I D)]. unfold window. repeat split;auto;intros;lia.
   + rewrite (GprPermitFlow.latchR _ _ _ _ _ L I) in E.
     rewrite (GprPositiveFlow.latchR _ _ _ _ _ _ L I) in F.
     rewrite (CsrPathOldFlow.latchR _ _ _ _ _ L I).
     destruct (IH (DutEdge.previous _ _ _ _ L) E F) as (p & [J [C [A [D [B W]]]]] & X).
     exists p. split;[|exact X]. split;[lia|]. refine (conj C (conj A (conj D (conj B _)))).
     intros k K. destruct (Nat.eq_dec k (S t)) as [->|G];[auto|apply W;lia].
Qed.
End CsrPathOldLaunch.
