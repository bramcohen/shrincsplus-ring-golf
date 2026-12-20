import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K1N53

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,53,28⟩
def factors := Factors.ofNum 4808 7882 5322

private def p28 : Recipe := ⟨0,65537,0xd1356ee4635a42600cfef17d3d22a03d00d3356ee4635a42600d1ef17d3d22a03d00d5356ee4635a42600d3ef17d3d22a03d00d7356ee4635a42600d5ef17d3d22a03d00d9356ee4635a42600d7ef17d3d22a03d00db356ee4635a42600d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨191,65538,0xd77c3b8be4e39ce00d77d53db53227fb00d77e0bf4ddc60f400d7b6483cc30257a00d7bf08886fcd2c700d7c40505d80efe600d7324699d7a79d900d778dea06728c6100d79f2f3d27fef7a00d9e914a7eb97f3d00d5d86eca29f47b000db3c71a355fcbcc00d730c6c5faf301e00db91c8a54938c1c00d77e8961e8460be00dbed2b3c7cef98500d7c72f099b6f3c200dd15f6595a81df700d7b6a230f69c48400dbb588f06f0f35200d17a13e2402a11200d77bdb75f68831000d77cf3c564c713d00d77dabdeef6aa3500d7b5d0672727bec00d7be90b2d3f293b00d7c38d303c3465900d731b9cc560bd9a00d77851d2e58d02200d79ea26fa66333b00d9010bdd406fb5c00d5d7fd735c0006800d94cd7a891582d700d7307c3e7a085cf00d9a6e7398ab079000d77e294bf9eaa0000db03a3431f3aa9100d7c6b733ff94a3400db22fc7c6431ef400d7b61563750084400d9aa079c2ca595400d17581a874f4ed4⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨284,65538,0xd7952896c826ff100d7977610b46f7dc0000000000000000000d744ba24271751700d74ef88a10318a40000000000000000000d3889042ae2545500d5149f2a824589000dbc818ab5dac87800d79e38f21b770fe00dbdaa6e716bb3ee00d7ab2b6625aa76100dbd6104af1653ec00d79908d858454c700dba9d51d8b447c900d7558d251faad7b00db303b0c9e3375000d54dc21f8e6f67f00d5d0f68e32778aa00cf040cb75ba1a940000000000000000000d793ca2c938ebab00d79617184b04e3d0000000000000000000d742b0b7a3a9a7200d74cecb6b0b1c2a0000000000000000000d37afb1ad61338100d50dbee745c785800d9e5c1468d3696e00d79d5567c20fdc100d9fa7585ffe1e3f00d7aa1c2441bc85000d9f69128fd1722300d797a97f0c7e3e500d9c89351052f0d500d7537fcb95306d100d945db7d1f08ab400d546d496de9a8d100d3dc1b467f64ebb00cd6b8d2c56ea065⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨205,71082,0xd5f6ed0863a8fae000000000000000000000000000000000000d53bfd3100bc181000000000000000000000000000000000000d15533b9734703400dba5b6cd23f4d3900d76ddb0537c8b1b00db7a787df4510cd00d742cd6e9f7a73400db3a55bcbe4371e00d5fa932acb0b40000d9ccd95311a63ca00d547ed1e1715a3300d7f7c248d2cca4500d1d4d94105cb3a200d33252a740839f900c9c939577659fc9000000000000000000000000000000000000d5ef809b042d110000000000000000000000000000000000000d532c2d930fba06000000000000000000000000000000000000d12d44010f56d1000d9c5420b85b116f00d76b5b3baceb5d000d9981db007aab3a00d73fca5bde6948300d953f76289b197f00d5f323de8548d9d00d7f48674036c7f700d53ea4a62906c7d00d711d4d464afc3200d1ab895469942f600d13d5dff4e3ff6200c95ba3311fcd92f⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨319,78152,0xd91220a94a2bc1500d5a072e4008112a00d7c0292d7841b8d00d5492ac3df14df600d74cfd82e5859e200d3bee324b50004300d5ad6a8cd74b62700d1df239c5dcf00700d38ae8b7b67eafe00cddb4c978b99a9600cd4091d8012452400c55a512a9110e44⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨436,83471,0xd13fad6c63076bd00d147958fbf5ef1500d14cc6f52167f1200cdfe1b618985a8500cf20ee1b2a8f3f500cf343b87bc83e7200c752d9be0c1cddf00c9b5daa3d82072800cb247e3ece4acfc00d7ca1863c83ab9800d3761a2989fd9b600d75938b91c108ec00d3120b7fc5706f900d5cf8d6eeead9ee00d15050aa88da44600d505b1cb5f5861500cf407b2e468b84200d18cdd71bb9794800cb51842702003b700c9cc5de490337f500c1739f39cdd23bc00d13f78764f63c3200d1476099abbb48900d14c91ff0dc448700cdfda77cf3ea29500cf20b428dfc17fe00cf34019571b627a00c7510a6dd1706ab00c9b538057fa163e00cb242cefa20b48600d5f1e3ea78002a800d375e4e19af01a500d5791b531e3e32800d311e3c3454de2900d3fc7043c5165e200d1501bb475369ba00d32122396dad08b00cf40413bfbbdc4b00cfbbb8daa7350a100cb5132d7d5c0b4400c7e6d6bfa79b60000c1725838981a1d6⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨469,87147,0xcdc13f27124485600cdcba7d2b10aeca0000000000000000000cb650fc8994262800cb901b90227c64a0000000000000000000c51abfc2c199fbd00c725990a759ec8c00d5643e7cd3d298c00d11e0e4688c2e2200d5010b83a6ba85200cf90950ec93587c00d3498f39052808e00cdd2e124e2bcc6200d166cc48d30348b00cbacaa26d0bb44a00cf0fe5463d8532500c7a1ded616cf83800c7108631dabdb4f00bdc523edbc80afa0000000000000000000cdc04b1a9fe91b400cdcab28cb720c610000000000000000000cb63a242d2f7a2300cb8ea965167b04d0000000000000000000c5141378577949000c7223fa8887a76a00d3845cfcbec0d8300d11daec4f8746c600d319b0d8de40e2e00cf8ff96b169bd0800d16a74ec198afcb00cdd1eb094dcc6d600cf8cfc4bbf1b86b00cbab350919511e000cd2f181716eb2f500c79e762050ea5de00c52edc4b43d0ee500bd94237a1045e49⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨532,89213,0xcb32a10938d8bfb000000000000000000000000000000000000c7f1c83b9ee3314000000000000000000000000000000000000c1e5d5757d0589200d1fb708d87fc4dd00cd93b50fa2ea84d00d165bc1de5d31a400cd13f4294f1ec0800cfbef1672b601f700cb383c422448b6d00cdd88fe96d6752700c9116d0aa81290f00cb550d2869fd65500c3b95137be404b700c34a3fd2810c8d800b9dc268c5771678000000000000000000000000000000000000cb310c9c805cd62000000000000000000000000000000000000c7ed18e9a02e71b000000000000000000000000000000000000c1d09b0c525db6400d1150c0443ff67b00cd928d836088d7b00cf88b519b50e39100cd12f87470ea28100cdec5b120d67f8700cb36a5aafe5871000cd05d901b3a456200c90f0a6a897c66400c97cdb80121327e00c3ae0f58899f1d300c1678c0fed8250000b99f0647826af9f⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨506,90782,0xcd7691d3549336e00cb0d1f5525cd8e100cd0482d33d5f55000c96781214ba9f3a00cb3dc82be60f7f000c786fbf0a3f77b100c943343f2dab2eb00c53a17ef4c7adf900c5ac7052ef695ce00bf76f36b04f60d700bd972b59cdd108300b5799561f1d191c⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨413,92698,0xc3aea87e052a0e500c3bc7e59f8a569500c3c5948b12df4bd00c10c85ba47c64a400c138efe8c985f4300c1523e7bd4f55ac68b92b4da6f99235c00bb60e7ee3f72d4600bbd4f983ff18eda00cbb37e929d3894f00c7550fa3ca4af7800cb254eafdc4b38500c5ba7a64502460b00c9561c901f68e6f00c3cbc55cb62e58500c7440d56f96035400c1624d8e01ed80400c377d6aa4c5305300bd0e013d0b010c100bb43403200c4fcc00b3060b9e25ad28000c3b8817a0aa2e7a00c3c65755fe1e42900c3cf6d87185825100c11555791f20e0a00c141bfa7a0e08a900c15b0e3aac4ff1268b95c83fe6b07f7700bb71e264071731f00bbe5f3f9c6bd4b400cdf4ab73ee601cb00c75b904a228fc2400cd5134068df33a200c5c30fa0c0de76f00cb894fb6711c4a100c3d59e58bba731800c9748c960d926b300c16b1d4cd94816a00c5b015faa8df32000bd167e77eed33af00bd73a0bd7c8277b00b31e61fc796f3ed⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨758,94216,0xbffc40039cff39600c105be574a669960000000000000000000bd4d3c3b7f364b700bd80640e2aab01b0000000000000000000b5eaca07fd4f50000b7e2806e9c4f39b00c905facb226af5900c3979a8fb4a0ef500c75b819e5832bac00c304597e994ece800c5904b1a915edbf00c10b0cbfb2c544d00c37e32938cb46f600bda27ae55f4c7fa00bfe58a57c8a476200b953fe1bd52956700b7ad7fe7b197d7400af461070b4e1e970000000000000000000c10acc3e199caf100c11287b9ac972c90000000000000000000bd64f55f81a9d1e00bd98d20a4a5aa6d0000000000000000000b730bd49ac3016100b90f20ee4488d9100cb2d2fe3a90197700c3a80a24b7edf8900c98f83745ac5d2900c30f64f0f02eb6800c7cc3357fb405e200c117e9fdf4339cb00c5b7658541b330400bdbb5ba35999ab100c3171a4e05edc9900b973787f2bebcff00b9edc71c0e5be0b00afa2a6145562eeb⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨846,94619,0xbd33df9d1bfae8f000000000000000000000000000000000000b9b8b3799658d32000000000000000000000000000000000000b39ef0f672250ab00c5346625de1d2c400bfdef79415967c800c398183f7ffdf9800bf3198544fa9d2c00c1d7208e8e29c7200bd3ae751d0dd53300bfc6bef5526bf6f00b9ee61835fb655a00bd27797f60710f500b56c5c82de56e1000b503e9ef976feff00ab6019480bb84bc000000000000000000000000000000000000bd4d94e6d695079000000000000000000000000000000000000b9eb28a1a281fe8000000000000000000000000000000000000b50da4b776e536400c7628daf68eaea000bffebfb0a477fcb00c5d52b6080d5abd00bf47622dfca159e00c50ed14ef1e833e00bd54db4c9abde4f00c30566b4b4a8df800bb1146bbcd56ef400bf53b1de408ffb000b5b05c026e1ab6400b72acfe242c9e0a00abecd87db0aa452⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨954,94640,0xc3a0d5b9758ee6600bd3595838ae29bc00c313a4b30d0797f00bb8e018df4a8e6900c13d557320ed0cd00b99ec4bc1a5e87200bf2e50d10a159f000b7446df1529ef0800bb7692fa2aad1af00b1c3787ffbcfcef00b34199b09330c1c00a9013b705024c20⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨517,107071,0xb75d156abe2cfc100b768f3eeb20de2300b770bf8add2074100b38cbf9de17103100b3cbf5d30f3465d00b3effa39c3dcdc968abea0f925ba68af00adf8da2aedab50300af4e736a70be2c100c11fecd806cd90400bb70512a84d6ed600bf509ba636095eb00b99e88602e9086a00bd5511c1261a18f00b7760f2360298ec00bb1d829026ec5d500b5036a94afc399e00b7356ba4a80427b00af80a691d73058400af19842da69b54c00a570074ecc125bf⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨273,105864,0xb39c7d3dc8a19f000b3a916f8388ca5e0000000000000000000aff64211535347000b1201dc53bd08b80000000000000000000a9729fe25cfc2c400ab5314c09fffa2400bd44e65940ce35500b79c73e2916b80500bb805ea17c9fdc100b5d66fa70e80dd000b98cb328917211200b3b1df861820fd300b7582747edfbfd500b138bed191805e700b397cfb640788c300abdf36557fdee5700ab60ccacdca823500a1b4b64d632f54e⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨329,104962,0xaffab8c46325233000000000000000000000000000000000000ad4ed9afd6499d6000000000000000000000000000000000000a72a390c5e359a300b97a792d13657b800b3df098f25dc2d300b7c4397189fd25200b3145bffee3e17000b5d973703fb38b300b1031ceb18e871f00b3a18483fe797ee00ad762e5909a503800aff42be8c3262ed00a7faa64cb011a1700a79a4dd17f12e40009dd0f6fa7eb3535⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨411,104718,0xb5c64158744caa200b11d7ed879251b000b50fb5455c1370900af4995cb011fc5a00b31bb26a65a1bda00ad32eb5519a60c500afeb854e3282e8f00a9a62928ee3429300ad156222908b8be00a3daa78c533f9ae00a3b2c4c48f4c6280099b6ead26a22284⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨289,105698,0xa94a526f4e2932d00a9552ec3b69296900a95c50ce37d532a00a571204a3fd166c00a5acd281a7678c700a5ced61ad9e74ce689d930389bcc5635009fbf67b9517002800a1292b3df5e851900b31343806193bc000ad554b98919ba3d00b145366899af10d00ab8414c90ce900800af4c742dfb7732300a9612ce0045e37d00ad15d204b454cf000a5e46ba275b596d00a924765585e58a000a1562183e243312009fea86c0b43510a009731af8b372dac0⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨256,106574,0xa587f25d9a8b0db00a593ba87c4668710000000000000000000a1d08f71479825a00a30afcd23450a7a00000000000000000009b47dfd0539f682009d3046cc925d71000af45a97f297fe0600a98f9b4bd4c60ec00ad7e3c05ff39aca00a7c3edfa1f11efa00ab867eb6bdf27ae00a59beffc813a92200a94cea0bbb4a1f900a3221b05cbe374600a57ee37306dcd74009dad563b887d070009d415a1638f79a600937ff1553f1d619⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨290,106632,0xa1e0ad3280df5ba0000000000000000000000000000000000009f35a42481025f9000000000000000000000000000000000000990df7c8f8cacc800ab828f23987e68300a5d74d538abe49600a9c64cf89e4e94800a50b4801a807ceb00a7d2feecff113ef00a1eb882a8c59baf00a592f75a84ccc17009f5a604d844871200a1d6bfe8a2e2b8f0099cb3695f8d282e0099855876e8e1c97008faa66324888dcf⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,106727,0xa7d140b792d015400a3198be4f73878900a710f876e777a6e00a13eb8f1b9ca73800a5175de2a8be2b3009f22ca8d13302c000a1da1e104c09dc1009b87bd8525aebe8009f0688fd5b37e090095b2c5b7bd9e3730095a09e640ff032a008b78c4935b50ffb⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,107441,0x9b3c4bac96bac29009b462594e7e4835009b4cb8937097a230097636c55bb97399009798da19fdbcc320097b70e6cf7f5405008f80ad31b8056860091bad62ad65fc5b00931c2b9989da99400a515c63b38df3b0009f4f478272cab2300a342e2b3cac5ca7009d77099c4c3aa3c00a1452cfe3c7fafa009b51131b824696a009f0c04ffa8c79510097ca09d0c03c181009b18a0c680543b2009343f871fc863e40091af858d56983b60089121272879702c⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,107753,0x976aed633ad4a43009775d0ae47311c7000000000000000000093a8b13cfdb47d20093e834e1f5ac42300000000000000000008bc7b9efff34a09008f08455768789cb00a13abcb7360aa41009b7ad1e729cec37009f6ccececf702830099a7098163a7ca6009d70435bd88216a00977d49c82610076009b3604a72d95530009508ea82779ccb500975e94f5160a2bd008f794c265ba85ce008d71f02bf2e8cbb007fbce901d427629⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,107556,0x939c5f9d8e6f6b40000000000000000000000000000000000008ffb2d24301a5fd00000000000000000000000000000000000087edb3c13bb30e1009d5ac0c7f39209e0097a12c6f2719cc4009b92daca87537440095d36473fde47110099983251ea0510b0093a6202536a142d009758a52cc9eccec00911eed91bdb415200937d946a42c29a9008b3ec785a7a022e00854e51a8d96fa3900790e55b10c2a8ef⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,107824,0x997d1840a0414720093c9fb76d59789f0097b84ebb2bc05020091fd202b2729a8b0095b75d09d11d6d3008fc04ddf43dee8c00936352c97511b19008d136bf5ac745a4008f56ff943c7088e00852147f19b08e8a007d04c1b8e497bf100000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,109658,0x8b86a8b0bd49265008b9b62f44190e03008ba71f60bbe020f0087393fd6e2cf8a500879716dcf8fcb3f0087c549d923759a3007b65729db392a74007fb51ad86fa7d8100812b3144a5957b8009595f70196ddc1a008fe4682315bf5730093c9fb725f81dc6008f053c87e5af1d00091b3a99723a23a8008baf1e880052be7008f408179dede0e20087e279914c1e7a30089dcb7ed6fffd0600815addc6f59825e0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,112280,0x876c2d51e4f9e2a00877e3da05dc56650000000000000000000831a82964653e8e008373b8b6e9a72da0000000000000000000770d3ea9a49a234007bc2ba97f512eda0091939ccb6788a45008bdcc2628747593008fbb915c1a7718f0089f3540e247f8ca008d983a2e488063c00878a385d74d34d1008b2552d28648e8e0083aab128a9671010085dbf6c13ba40cb007d65ad7e625e2f20000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114168,0x8355402d20e8d0f0000000000000000000000000000000000007f232046d5479920000000000000000000000000000000000007315a3056d07ae9008d7cbb6d1dab6c90087be8094c08efdb008b9b73506ee85830085cb69f60a6357a008973ffcf3dcce78008362e7a11611ba1008708eac30a6ff88007f72ac22375767c0081c0cd012cfb3cc00790d6b0306d40460000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115447,0x895b9ad14754b9a008395ad77aaf13630087730a33140087300819b9f3ca6f95670085496a83c343a84007f35792218062ca0081c59060a918c41007b1f44a789c1c99007d615f295379979006f4be88e5ef91590000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 2119649601075896347161905416960473067605243334722788287948739782

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K1N53
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
