From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutExLoadMux.
Import ExLoadMux.
From Huma Require Import HumaDutStqPack HumaDutExLoadRob HumaDutLdTrace.
From Huma Require Import HumaDutPtwNextLineArray HumaDutWalkNext HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextDrobCheck HumaDutPtwNextDrobStep HumaDutMatchDiagTrace
  HumaDutStqWrite HumaDutRobFlags.
From Huma Require Import HumaDutPtwNextDPaths.
From Huma Require Import HumaDutPtwNextDChoice.
Module PtwDSolve.
Import ArbBus PtwDrobCheck PtwDPaths PtwDChoice.
Section Caching.
Variables ps qs:list nat.
Let f:=cache cells ps.
Let g:=cache inputs qs.
Lemma tap_eq t n : tapb f t n=tapb cell t n.
Proof. unfold tapb,widthb,f,cell. now rewrite cache_ok. Qed.
Lemma bus_eq b : validb f b=validb cell b.
Proof. induction b;cbn [validb];now rewrite ?tap_eq,?IHb1,?IHb2. Qed.
Lemma branch_eq w a : ok f g w a=ok cell ext w a.
Proof. destruct a;cbn [ok];unfold inputb,g,ext; now rewrite ?cache_ok,?bus_eq. Qed.
Lemma restore t fs target : check f g t fs target=check cell ext t fs target.
Proof.
 revert fs target. induction t as [|o w u l r a A b B];intros fs [[k i]|];try reflexivity.
 cbn [check]. rewrite tap_eq,!branch_eq.
 assert (C:forall x y z, lineb f x y false z=lineb cell x y false z) by
   (intros;unfold lineb,f,cell;now rewrite cache_ok).
 rewrite C. unfold next. destruct l,r;now rewrite ?A,?B.
Qed.
End Caching.
Record stage:=Stage { first:point; early:point; dest:point; pack0:path; pack1:path; consumed:path }.
Definition inputs_of q:facts:=[(first q,false);(early q,false)].
Definition verify f g q :=
 let p:=inputs_of q in
 check f g (pack0 q) p (Some (fst (dest q),61)) &&
 check f g (pack1 q) p (Some (fst (dest q),0)) &&
 check f g (consumed q) p (Some (snd (dest q),0)).
Definition empty st k:=sense st (k,61)=false /\ sense st (k,0)=false.
Lemma stage_ok d st q : observed d st -> routed d st -> verify cell ext q=true ->
 sense st (first q)=false -> sense st (early q)=false ->
 empty st (fst (dest q)) /\ sense st (snd (dest q),0)=false.
Proof.
 unfold verify. rewrite !andb_true_iff. intros H U [[A B] C] E F.
 assert (K:holds st (inputs_of q)).
 { intros x b [X|[X|X]];[injection X as <- <-;assumption|injection X as <- <-;assumption|contradiction]. }
 exact (conj (conj (sound _ _ H U _ _ _ K A) (sound _ _ H U _ _ _ K B)) (sound _ _ H U _ _ _ K C)).
Qed.
End PtwDSolve.
