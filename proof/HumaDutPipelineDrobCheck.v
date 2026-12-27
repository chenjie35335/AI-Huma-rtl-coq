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
From Huma Require Import HumaDutPtwNextDrob HumaDutPtwNextDrobRead HumaDutPtwNextDrobCheck
  HumaDutPtwNextDrobMatrix HumaDutPtwNextDrobStep.
From Huma Require Import HumaDutPtwNextDrobHistory HumaDutPipelineDrobFlag.
Module PipelineDrobCheck.
Import PtwDrobCheck.
Definition field z (l:link):=t l (if 340317<=?z then 185 else 166) (PipelineDrobFlag.offset z).
Fixpoint checks f g k r xs ys :=
 match xs,ys with
 | [],[]=>widthb f k 1
 | s::ss,u::us=>
   let z:=id (data u) in let a:=field z (data s) in
   (id (enable s)=?id (enable u)) && widthb f (enable s) 1 &&
   (id (data s)=?PipelineDrobFlag.pin z) && widthb f (data s) (Bus.size a) &&
   inputb g (filler s) &&
   lineb f (branch s) 1 false (VExprCond (op (enable s)) (tap_expr 1 a) (op (head k ss))) &&
   lineb f (outp s) 1 false (VExprCond (op r) (op (filler s)) (op (branch s))) &&
   checks f g k r ss us
 | _,_=>false end.
Definition check f g e u :=
 (id (erase e)=?id (erase u)) && widthb f (erase e) 1 &&
 lineb f (regq e) 1 true (op (din e)) &&
 lineb f (din e) 1 false (VExprCond (op (erase e)) (RV.lit 1 0) (op (head (regq e) (chain e)))) &&
 checks f g (regq e) (erase e) (chain e) (chain u).
Lemma restore ps qs e u: check (cache cells ps) (cache inputs qs) e u=check cell ext e u.
Proof.
 unfold check. assert (E:forall xs ys, checks (cache cells ps) (cache inputs qs) (regq e) (erase e) xs ys =
    checks cell ext (regq e) (erase e) xs ys).
 { induction xs as [|s ss X];intros [|v vs];cbn [checks];try reflexivity;try rewrite X;
   unfold widthb,inputb,lineb,cell,ext;now rewrite !cache_ok. }
 rewrite E. unfold widthb,lineb,cell. now rewrite !cache_ok.
Qed.
End PipelineDrobCheck.
