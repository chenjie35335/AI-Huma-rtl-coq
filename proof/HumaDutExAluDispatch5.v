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
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutExAlu HumaDutExMulProducer HumaDutExMulRetire
 HumaDutStatusBits HumaDutArbHistory HumaDutGprData HumaDutFetchLine HumaDutCsrEvent.
From Huma Require Import HumaDutExAluEnable HumaDutExAluIssue HumaDutExAluGpr HumaDutExMulPermit
 HumaDutExMulDispatch HumaDutExMulIssue HumaDutExMulMask HumaDutExAluPath5 HumaDutExAluExecute5.
Module ExAluDispatch5.
Import StatusBits ExAluGpr ExMulProducer ExMulRetire ExMulMask.
Definition port := ExAluEnable.Port (L 17093 483 890) (L 52926 508 50) (L 52927 486 65) (L 52928 510 705) (L 52930 320 78) (L 52931 511 654) (L 329553 513 723) (L 236296 849 324) (L 52914 100 114) (L 52915 106 2) (L 52916 295 46) (L 52918 110 384) (L 52919 296 102).
Definition path := ExMulDispatch.Path (L 52932 651 534) (L 52933 743 668) (L 329552 744 748) (L 236271 849 299) (L 236291 849 319) (L 236293 849 321) (L 236279 849 307) (L 236283 849 311).
Definition more := ExAluIssue.Extra (L 236285 849 313) (L 236280 849 308) (L 236292 849 320) (L 236290 849 318) (L 236270 849 298).
Definition fresh := (Cat (Cat (Cat (pin 129711 502 828 32) (pin 129738 501 539 1)) (Cat (pin 129774 501 540 1) (pin 129825 501 130 32))) (Cat (Cat (Cat (sub 17093 483 890 165 158 7) (pin 333493 650 794 32)) (Cat (pin 331706 650 812 32) (Lit 3 0))) (Cat (Cat (sub 17093 483 890 165 131 6) (sub 17093 483 890 165 125 3)) (Cat (sub 17093 483 890 165 38 82) (sub 17093 483 890 165 0 26))))).
Definition old := (Cat (Cat (Cat (Cat (pin 236286 849 314 32) (pin 236278 849 306 1)) (Cat (pin 236276 849 304 1) (pin 236277 849 305 32))) (Cat (Cat (Cat (pin 236271 849 299 7) (pin 236291 849 319 32)) (Cat (pin 236293 849 321 32) (pin 236272 849 300 1))) (Cat (Cat (pin 236273 849 301 1) (pin 236274 849 302 1)) (Cat (pin 236275 849 303 6) (pin 236282 849 310 1))))) (Cat (Cat (Cat (Cat (pin 236270 849 298 1) (pin 236289 849 317 1)) (Cat (pin 236290 849 318 1) (pin 236292 849 320 1))) (Cat (Cat (pin 236283 849 311 1) (pin 236279 849 307 3)) (Cat (pin 236280 849 308 7) (pin 236281 849 309 32)))) (Cat (Cat (Cat (pin 236268 849 296 5) (pin 236269 849 297 32)) (Cat (pin 236288 849 316 7) (pin 236295 849 323 6))) (Cat (Cat (pin 236294 849 322 1) (pin 236284 849 312 6)) (Cat (pin 236287 849 315 1) (pin 236285 849 313 5)))))).
Lemma connection : ExAluEnable.wired port.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma captured : ExMulDispatch.checked path.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma extra_fields : ExAluIssue.valid path more.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma chosen : ExMulIssue.chosen (L 52932 651 534) (L 52928 510 705) fresh old.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Theorem trace5 start env snapshots j k c n :
  DutTrace.legal start env snapshots (S k) -> DutTrace.signal (env j) reset_n_id 1 1 ->
  let prev:=fst (snapshots j) in let st:=fst (snapshots (S j)) in let wb:=fst (snapshots (S (S j))) in
  let commit:=fst (snapshots (S k)) in let i:=Slots.slot (env (S k)) in
  let u:=word prev 17093 in let tag:=field u 158 7 in
  flag prev 52926=true -> field u 0 5=1 -> field u 114 3=ExAlu.code c ->
  field u 107 7=ExAlu.funct7 c -> field u 117 1=0 -> field u 118 1=0 ->
  field u 119 1=0 -> field u 126 1=1 ->
  flag st 53563=false -> flag st PhysicalGuard.running=true -> flag wb PhysicalGuard.running=true ->
  unique st tag lane5 -> retained env snapshots (S (S j)) k tag ->
  ExAlu.encoding (FetchLine.instruction (fst (snapshots k)) i) c ->
  operands commit (word prev 333493) (word prev 331706) -> (69<=n<=70)%nat -> PhysicalEvent.passes commit n.
Proof.
  intros L R prev st wb commit i u tag I Ty F3 F7 Iw Imm Pc Den Flush A B U T E O Z.
  pose proof (proj1 T) as Bound.
  pose proof (earlier _ _ _ _ (S j) L ltac:(lia)) as L1.
  pose proof (PrfEdge.running _ _ _ _ L1 R) as Edge.
  destruct (Frame.at_edge _ _ _ _ L1) as [a J].
  destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L1)) as [d H].
  destruct (ExAluEnable.pushed _ _ _ Edge connection (conj I Ty)) as [Fire Valid].
  destruct (ExMulPermit.no_flush _ _ J Flush) as [X0 X1].
  pose proof (ExAluEnable.enabled _ _ _ J connection Valid X0 X1) as En.
  pose proof (ExMulIssue.select _ _ _ _ _ _ H chosen Fire) as S0.
  set (h:=data prev (match fresh with Cat q _ => q | q => q end)).
  change (word prev 52932 = ExMulIssue.packet257 h (word prev 333493) (word prev 331706) u) in S0.
  pose proof (ExMulIssue.projection h (word prev 333493) (word prev 331706) u
    (proj1 (PhysicalPc.get _ _ H 333493 32 650 794 ltac:(vm_compute;auto))) (proj1 (PhysicalPc.get _ _ H 331706 32 650 812 ltac:(vm_compute;auto)))) as S1.
  rewrite <- S0 in S1.
  destruct (ExMulDispatch.dispatch _ _ _ _ _ _ Edge captured S1) as (Tag & X & Y & C & W).
  destruct (ExAluIssue.sampled _ _ _ _ _ _ _ _ Edge captured extra_fields S0) as (P & F & G & D & V).
  cbn [path more ExMulDispatch.dest ExMulDispatch.src1 ExMulDispatch.src2 ExMulDispatch.func
    ExMulDispatch.isword ExAluIssue.opkind ExAluIssue.funct ExAluIssue.imm ExAluIssue.pcsel
    ExAluIssue.enable id] in Tag,X,Y,C,W,P,F,G,D,V.
  fold st in Tag,X,Y,C,W,P,F,G,D,V. fold tag in Tag.
  rewrite F3 in C. rewrite F7 in F. rewrite Ty in P. rewrite Iw in W. rewrite Imm in G.
  rewrite Pc in D. rewrite Den in V. rewrite <- Tag in U,T. rewrite <- X,<- Y in O.
  exact (ExAluExecute5.trace5 _ _ _ _ _ c n L En V Flush A B C F P W G
    ltac:(unfold flag;fold st;rewrite D;reflexivity) U T E O Z).
Qed.
End ExAluDispatch5.
