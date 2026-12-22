import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K2N64

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,64,28⟩
def factors := Factors.ofNum 4270 5170 4433

private def p28 : Recipe := ⟨0,65537,0xcf95ee0a070b8cf00cf44be6e6c093d900d195ee0a070b8cf00d144be6e6c093d900d395ee0a070b8cf00d344be6e6c093d900d595ee0a070b8cf00d544be6e6c093d900d795ee0a070b8cf00d744be6e6c093d900d995ee0a070b8cf00d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨40,65538,0xd7148184464fa0a00d7153961124b46900d715b22282cbfec00d753691558be67f00d759268c8dcd28d00d75c6bd49cfc4b700d72df10c680637200d75c3ef09ec9afe00d77560a7246b6c500d94ff6138aaf4a400d545a5b023c3b5f00d9baaa4c1cfd4b800d5acadfd8b5f49900db21405c2c5fdfc00d7160467a1542be00db748963227e4af00d75e7f23aacfa8000dbcbd01f943d19c00d784c223878070200dbb8d010c2cfd1b00d1a17c8ab58547300d7114d5ee9d4a5b00d712053bb5d04b900d7127dfd265103d00d74f36140886fdf00d754f38b3d95bed00d75838d34cc4e1700d7288aaa266c37100d756d88e5d2fafe00d76ffa44e2d16c400d5cee7bf5357fd000d54208c1d8a2dee00d73106bb162f10b00d5a7d97bd703ac500d78ea0ea78f925400d712d04244d930f00d90082f7c31991f00d75a4c225a983e100d93a8f1f516034500d77f5bc145e670100d9196486a122dd400d16bad1197c55bf⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨63,65538,0xd751625c264578800d7530d1f6f1a7d10000000000000000000d71ea1aebeb4e2000d726643a7d1d6170000000000000000000d397ee94865973200d51039a502d24d000db6050ea22c245a00d742544d2e955d300db7897ffc920f1900d7560174d07747100db81abce69e96f900d75430a4ac0828f00db6cbe9d37346b300d72b5e485f7171800db155ab3a01095c00d53f3a063ea4ac600d70d07b5329a4f000cf5867c14c85c5a0000000000000000000d747c884e473f4300d7496e8a5d624060000000000000000000d713d6504379a6800d71b835040864cb0000000000000000000d368255ac86398500d3ef004410f9ac800d7eb7c11b1ba89700d73aae0b11f999800d90713e18a227e800d74d66b6de5fd0f00d90de1443c57a4d00d74a8ed4a40618f00d7ffc9a82593a6100d7206fb2091de2c00d784a6b7ea7c31800d525fe37861a83c00d369192a8677f8100cd6327193378c2e⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨48,69944,0xd5c841c5c4b6e3d000000000000000000000000000000000000d52dc7efc8238a8000000000000000000000000000000000000d1822cccabd52fb00db67b8c1dfff7e900d73a177a5e3d58000db49be396f4270600d71b7c090fd9f4000db19648002b703800d5cb3ee9cd8c9f700d9ac2de0b0aa18800d537db89cc8ab8c00d7f40a91039964a00d1f5a3c19499c9500d392c102a908b1200cb48942d1860fd5000000000000000000000000000000000000d5a9c7e16c63be7000000000000000000000000000000000000d50f93c52eabaaa000000000000000000000000000000000000d11dc172dcf4d4700d7fa8ce5a73c1af00d72b9968fd8e23700d7d1bd28a16510900d70c79ba2330bfd00d78e8c7284d5aa800d5acb0b7d543e0a00d7305cbfa52a01900d5195958b92e90b00d56369cddc181f800d18bc7290346c3300d1102bf4ea24c4c00c96c97d6f34ed82⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨177,77317,0xd74878fa661a85000d5666eeaba0de0900d711dd2fb00bfcf00d51ec612cee2ede00d5a25398f0cae3100d38bc4665e5746e00d518ef26f2ebfb000d1b237b087db89400d31667e5eed336d00cdc63f3b0e3ac2000cd2731ee63d2b2100c57e0533f1c0be6⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨377,82790,0xd123fb151a04d0c00d12afbad2a2431300d12f95003a38cca00cddf0cdfd7e3dd100cf0e39c5cc1ba0c00cf1fb7ea2de797f00c753d6220e58eab00c9acff44d20e3f700cb1cce66fafdd1400d79677e5d835e5c00d34ceaa0563b08400d73515299c517c300d1ec914e2a9170300d5a40907a7295d200d132b71aaa46d6d00d3e2493ce51004e00cf2ad1954abb8ff00d1792928b41f1b800cb47d5cc490910900c9ebea88998936100c18719a22ba896000d12200168e4b3b500d12900ae9e6a9bd00d12d9a01ae7f37400cddaa5d31ab713e00cf0c063f6d853c300cf1d8463cf5133500c74703f0a3849fd00c9a6962c1ca419f00cb1999daa048be800d5219b332849e1700d34af45b611833b00d3ba9b53e97317e00d1e99f896e5012800d32df02ad714e7300d130bc1c1e8d41600d15d1a81b0e076200cf289e0eec252b700cf13ee907abb4c600cb44a13fee53fde00c7535eac049acdc00c178967d22caf7b⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨434,86534,0xcda570d6937917700cdaedd36a65884d0000000000000000000cb57dd352020e5900cb7f8be7469fccb0000000000000000000c5225b4ec03318800c725158d1ac02f400d545415e24b3ac900d105de1b39e865800d3d93bd5b5c70bf00cf720ed2b48a91000d332cfce484325100cdb566c513761ea00d1533f267ec235200cb99da47f2c81f400cf077a9aa919b2b00c79cd879ef46cc600c71ed4b293b72ae00bde6dad8d7dbb670000000000000000000cd9eef94ddabc2600cda8503b8af80ce0000000000000000000cb505e50d44402000cb77dfd5656e1b40000000000000000000c50aa6e249ebc4700c7183e98b6d152d00d1d0ea7467591fa00d102967a63ba17c00d153f21475885ec00cf6d2a4e9b2d53100cfba53da5092eaa00cdaed1cd233706500cdebe8147f3f3fd00cb92118af6d8ddf00cb80a8c4732303a00c78f66d748c7be700c3979c75a3efbb000bd99c327f1018a2⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨479,88677,0xcb267197900dd40000000000000000000000000000000000000c7e8a300387720d000000000000000000000000000000000000c1fac901d9014d800d1db9566d6f0be100cd7b4d5b48e9d6d00d151d120422087700cd05731c70dc3e500cfaa6c048ac47b500cb2ba2a109c985500cdc9137022fa6fb00c90b4f610ee51af00cb50f8ff2f59a5500c3bfa383ac7649a00c362afe9865e80200bb0540ca8acde49000000000000000000000000000000000000cb1e57619c42d3e000000000000000000000000000000000000c7d5c259325a9ea000000000000000000000000000000000000c1c0d33fb301eee00cf5476cbc8ae9a000cd7341beea3cb7f00cde63221e480de300cbfed0cbe25735000cd33e88f444616e00cb2378f8c00cabe00cb4bf685b72cfbc00c9019e06642c90900c7ecfa9ff15a04000c39f4f7ec5cf30500bff5b4bd4ab7d2f00b9a34028680bd2c⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨434,90361,0xcbd7800067f28aa00c9f79c71681fb5800cb4a25b745617e500c9522bde083439b00c9968e48ef7f2e700c7728077cb427e400c7a2f4bbbaf1ad100c52c8401dcdd8c300c51c02f9c38e3c400bf6ad6393173e2900bd25dd27e54146600b567b4406285ca7⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨298,92387,0xc39d701a491ec1e00c3aa8c6a82ac9c700c3b328bf26ba10900c1040dcaa19dc2900c12e8c749846f6d00c146c2f8408e6357eb9295b3be0149d300bb59a5201f05b2a00bbc9f6b6b315dd700cb9d4b4288aecce00c7440cd4616a78400cb1759133af871200c5a60ae933bb6ce00c94755cb3a4f8a900c3b9068ad94d93b00c737c4101fc937800c15620531b1d5af00c36c6f7a8c7ec5100bd075a1310d4d8500bb4255df43f75a500b30b938b51bfc0d00c3a5e9ce668222f00c3b3061ea00ffd800c3bba273441d71800c10ba7839a7376c00c136262d911cab000c14e5cb139641777eb955bccb66a789100bb685c7e3cb181300bbd8ae14d0c1ac000cdae4bc31d5e3d800c749a3e137953f000cd22d6f54d7d79600c5ad6c063749f5900cb54cd0abe8da0500c3c1803ef6b0f4b00c9449758e997f6b00c15dba0c13f30f200c57b6d708f165c100bd0eb5c21faabfa00bd4f98779b3b1f400b321286584e950c⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨623,93978,0xbfed5eed0d68f9200bffbeeddd2e7f5f0000000000000000000bd46cfe1037b9df00bd780204a4608450000000000000000000b5f74be504542ce00b7e28bf4ef0d46900c7f7bb44c72d0f900c388322e00d07b900c74f083f3a6da8e00c1f692d04251de300c5836e6b2c2cc7c00c1030972ca9b27700c373d051d80529400bd98c87ead4382400bfdc860420b82de00b9513719710344000b7bf7ad1abb46df00af59aa80bbf88090000000000000000000c101bbb93296f1c00c1091cc7e2a94dd0000000000000000000bd5ba36b4ef974000bd8d718c405bbbb0000000000000000000b731018012dd23d00b90bdb8fc5a7d0800cb063a1879bf51100c396760aab992d500c95cd08e144cfbe00c304e21117f18ef00c7935e8e04d5ff400c10e3fe33c7c38e00c5831bfbb5f01fb00bdae9b0289163a900c1f020677c30c1900b96d2fc61dc435e00b9d1e3571bccb2100afb43ffa9f64b77⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨708,94399,0xbd2e66bf8b87299000000000000000000000000000000000000b9b5f4099d3ab9b000000000000000000000000000000000000b3b1178b20ba9a000c52c033363ed4fc00bfd24aea2fd2c5000c38e12c7d01fc4e00bf2a6bdec4770b700c1cd6e7282af73900bd352e24100b22800bfc01086e9920f600b9e9e63d2ef7f7400bd268612d9cb4b900b572860d19ff15600b5162c905098c6f00ab809f284e197c2000000000000000000000000000000000000bd451bbbceefcc6000000000000000000000000000000000000b9e2ebdbb803637000000000000000000000000000000000000b5116cc6f5bba2e00c7385ab51921ab000bfee2bdcc9cc5d500c59e72fd986793900bf3d932347493f000c3e069e5a89fbb600bd4c19a69b8dee200c1d27f34f65dd9800bb0c2ea4833116600bf32a3c6d050f0900b5b0533be92eddc00b7219e15a0698fe00ad06bf7f9b46ee7⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨799,94390,0xc373c12f010661b00bd2e68af11a244000c1ed3b2e9b2e6ba00bb85e7bd657545300c11d5a464d918aa00b9987a25262deb900bf1211146c37c2f00b742ba5ecfb9e5500bb596cdccd378ed00b1cef032ee0d9c000b34036f4513e62900a919adfc7666706⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨476,99419,0xb708e95638cf32100b7111971e66ebc300b7167a1bd90bb7000b34dfae3b388a7b00b37f934cee4b83500b39bd58ad5243477eabdb7cfd1dc853b00adde19a0aa2226a00af39bf2f349885600bf58b423d97863d00b9d6c5a28f1bf7700bdb22d43b52eb7400b91e0e7f1d0d12900bbdd54ef6eeb49c00b71a2405492058500b9b393f796aff9300b3adc421fc3d27e00b705cbf9881578100af67763bfe615b900af174bd8f5f21b500a5a04f5a69856eb⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨320,100272,0xb34f046c0c20b9200b3584455b0eef330000000000000000000afbf3f585f71f9d00affb1b4ae1424570000000000000000000a973664def18ad100ab4f40fab2948ac00bbb3d352c3f866b00b72529e6403595400bb10a4b2705f4bc00b56275b1eb7ed4200b92bc42cb0ce9c700b35eb4ae9b9e82700b716bf36e96e70300b11174500cf0f8400b367f5a7a2c619900abd09873aabc9fe00ab6fddde4f11e8b00a3037622c766787⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨374,100372,0xafb39487db04b72000000000000000000000000000000000000ad37a891106c9bc000000000000000000000000000000000000a73b83f1dcb616800b9144d4c06ef10900b370b38b95509c500b759e3ed8cdbb7d00b1bea444a808bd800b57decaaada8d5500afbc88600d489f200b36585f346cffea00ad5885d8f89abb300afcdec908e4119200a903a140d16f6b200a7c7b4887b99b9a009f23975c45c3569⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨453,100680,0xb563333a7a6511900afd523c5e73e99c00b3bace6bb88506800af1ac0d36d4e36a00b1e4ecfc767382f00ad15f5f669392ac00afbc1c86a43da8700a99a7e15e6279a800ad0e49b93a63e8400a504815d2ce180e00a5044997634f735009b2610e584c7f74⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨313,101917,0xa93c7a92528137500a9465092443edeb00a94cc65253bb51600a57d8b4d05839b500a5b797205cb81b100a5d8aa0d62758407e9df070f0fa6105a00a101586eea4b10000a151fc991e0ac9a00b1c908dee7a15f800ad290ef01fd768b00b118998d2f2b9c300ab5fcf54ca22a8300af2c34eed02608d00a9512d02b36b26e00ad090ec8af4185100a5eda6dc1dcb36200a92e95ff9576c4400a18356ffb27d42600a1336ec988e3b0a0097b3276fce4b0d2⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨288,102917,0xa58ae27cd1ddbef00a595f49ff1012de0000000000000000000a1f9570b31c117300a31f532b7f1649000000000000000000009b9d0c350fc7682009d6e0687c0cff6000af1da329072b34a00a96f085b860f47100ad5beaab9534bd900a7afa92d6e2b9a800ab735ed4aa2077500a59da9ac5ebf92000a94dba2b3698cbb00a33661186b31e7b00a59d351703b0b9a009df985e97a69205009da4a8c998f05fb00951b3275aa3e768⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨350,103073,0xa1fc2ce37d563020000000000000000000000000000000000009f5f7c8d33409560000000000000000000000000000000000009961f54d306a57f00ab65b1458983ff500a5c825184f467a000a9b3ce41be275ab00a50cb714aec1f8900a7d374604a4b85800a30365b2ecfda5b00a5a8534cbff76a9009f85389a4402f4a00a309a6a54360180009b1e6d0835fb11a009b069f8e0010680009144ab4d8cb0ca3⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103275,0xa7c66ff9381ffd200a31f17691b1e7b600a7141c5ec90d7f400a15139ee796d99e00a5268e19a12fb92009f42c1ab35a9c7e00a306e415fe68e14009bd0ac078dc6e73009f391fc526a725b009725e46019b2d7f00972fe2827f90f94008d34842be5b448a⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103991,0x9b7316bcc98b948009b7e05ddc646d8f009b8551dd3b2d7030097c1b90b44f60400099008c9fd79fa810099127690411169100911de318acb239400933845b83c7f1c500938d1be90b8b7c800a51d8c44762912d009f67c9e5c03dbef00a357bd37e3a7c5a009da1b3f36a05a5c00a1691e9e909a23c009b8a26e92fc40bd009f39e4ee871fedc00991db89a6f0d24d009b650aff02e348f0093c2ea92ac4e53e00934f4b9741185bd0089cc23db279bbd6⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104267,0x97d240d312f59ba0097dec924eef53580000000000000000000952dd4aa0193acb00955492a2fa2776d00000000000000000008de6fef7275ffa4008fc270470d8121700a15d96c367a02da009bb7fd773129c87009fa4a20e63187e80099ff65ad98d9819009dbcd7ae895adb80097e76074f19c349009b8d5c668c5920100956def37e5bfa840097ed9bd018f615600912ecad4fa71721008fd3ec22b5dd23100873377ad5ffeed9⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103713,0x9522be06252f94b000000000000000000000000000000000000919016f836046110000000000000000000000000000000000008b5843585db57ea009da33239f2e41db009907f5e9bf93495009bfafb5ce031926009734cc5d0a6170c009b0e4cf438c4223009528b6c8d7e06ac0097e812f1b012aca0091bad01f31321c200952edd90b558865008d3a6e468f8f9f3008b97045242b5a84007f34ad752f53290⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103614,0x99e96e61ba59fa5009533f43a1ea71ba0099278c7cbb826c600936747292475f9d0097386aac0327abe0091535fd49008f1e009511fe9c6a6ac7a008dd743e98771390009133511f0a7ca3c0087adc39021081870083b5f80036546bd0077a40b7809b4d7a⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,104911,0x8d4705734552c14008d56b6632d24ed3008d5f98ca4d4c65e00893dd61f6094e0f00898e1ea2cedb3cf0089b5a5060ee0123007f182c69c793d2b0083485a056186d250083c027170e1fa9100971791ccb1d1cde00915df867fca0ba300954b5eab0484d9d008f8eafdd3854157009351182aea69d11008d65a685ae7d11b00911280831f26ca50089ce9d5563e2c03008d02a4b7e50d6610085037d39377b139007b8792c659e315400000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,106888,0x8952db5ac81fdfe0089615913f8ab45c0000000000000000000854b4c697d1bfdb00859bca1fdf998cd000000000000000000079a613bcd6a46c5007f529601552d7ca00932dae8323f7808008d76b263fa488c000915e66093310d0a008ba16c30d75c14a008f5c0608990fc5b00896af9170dcc797008d17df857144b090085cd739b3dd573b008919bb331eb9dc900810be0cd18ef3400000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,108182,0x85605fa7f062d27000000000000000000000000000000000000817395de2bb307100000000000000000000000000000000000075b33b938220915008f38ab6cc9d1e4e0089825dfc285c0f8008d66ddc3cab9e920087a9291ad640c7e008b6016873581b9b00856c286dc0803c7008918ad2921fbb510081bf646b016309900851a828155ff27e007b94c590b89db010000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,109217,0x8b3ba8e1ee6bdb10085847aaf3fcca7b0089661f8f5d4d86a0083a5aa17e165cbf0087585c632fafa8f00815e4af6c891ac80085069e003ae53c9007d7dd0e1db367b7007fce2e32d0befdd00730427c5d10aff00000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1490284892779984789083183956038499293936793076286629881928655313

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K2N64
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
